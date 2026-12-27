module

public import ChristoffelMinkowski.Interior
public import ChristoffelMinkowski.Patching
public import Mathlib.Analysis.Convex.Strict

/-!
# Uniqueness of the geometry of the moving embedding

The local uniqueness assertion only has to identify the positions.
The outward unit normal is unique. Ordering the principal curvatures
then identifies them even when the principal frame is not unique.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W V : ℝ → Slice n} {t : ℝ}

private theorem reverse_order {s : Directions n → ℝ} {u : Directions n} {c : Fin n → ℝ}
    (h : PrincipalRadii s u (fun i => (c i)⁻¹)) (hc : Monotone c) :
    Monotone ((fun i => (c i)⁻¹) ∘ Fin.revPerm) := by
  intro i j hij
  exact inv_anti₀ (inv_pos.mp (h.1 j.rev)) (hc (Fin.rev_le_rev.mpr hij))

private theorem radius_le {s : Directions n → ℝ} {u : Directions n} {c d : Fin n → ℝ}
    (hc : PrincipalRadii s u (fun i => (c i)⁻¹)) (hd : PrincipalRadii s u (fun i => (d i)⁻¹))
    (h₁ : Monotone c) (h₂ : Monotone d) (i : Fin n) : (c i)⁻¹ ≤ (d i)⁻¹ := by
  obtain ⟨e, he⟩ := (hc.reorder Fin.revPerm).2
  obtain ⟨f, hf⟩ := (hd.reorder Fin.revPerm).2
  suffices H : ((fun j => (c j)⁻¹) ∘ Fin.revPerm) i.rev ≤
      ((fun j => (d j)⁻¹) ∘ Fin.revPerm) i.rev + 0 by simpa using H
  apply compare_diagonal e f (reverse_order hc h₁) (reverse_order hd h₂)
  intro w hw
  let v : Directions n := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hw⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  rw [add_zero]
  exact (radius_unique (he v ho) (hf v ho)).le

private theorem eq_slice {Y Z : Slice n} (hx : Y.X = Z.X) (hd : Y.D = Z.D)
    (hn : Y.ν = Z.ν) (hc : Y.κ = Z.κ) (hp : Y.p = Z.p) : Y = Z := by
  cases Y
  cases Z
  simp_all

theorem SolvesAt.eq_of_position (hw : SolvesAt k φ W t) (hv : SolvesAt k φ V t)
    (hx : (W t).X = (V t).X) : W t = V t := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hn : (W t).ν = (V t).ν := by
    funext y
    apply hw.outward.unique
    rw [hx]
    exact hv.outward.supporting y
  have hp : (W t).p = (V t).p := by
    have h := hw.density
    rw [hx] at h
    exact ContinuousMap.coe_injective (h.density_unique hv.density)
  have hc : (W t).κ = (V t).κ := by
    funext y i
    have h := hw.radii y
    rw [hx, hn] at h
    exact inv_injective (le_antisymm (radius_le h (hv.radii y) (hw.ordered y) (hv.ordered y) i)
      (radius_le (hv.radii y) h (hv.ordered y) (hw.ordered y) i))
  refine eq_slice hx ?_ hn hc hp
  funext y
  rw [hw.motion, hv.motion, velocity, velocity, hc, hp, hn]

/-- The uniqueness input for the short-time problem concerns only the
maps into Euclidean space and the initial parametrization. -/
def ShortEmbeddingUniqueness (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ W V : ℝ → Slice n, (W a).X = (V a).X →
    SolvesOn k φ W a b → SolvesOn k φ V a b →
      ∃ d > a, ∀ t ∈ Ico a d, (W t).X = (V t).X

theorem ShortEmbeddingUniqueness.unique (hu : ShortEmbeddingUniqueness k φ) :
    ShortUniqueness k φ := by
  intro a b hab W V he hw hv
  obtain ⟨d, hd, hx⟩ := hu a b hab W V he hw hv
  refine ⟨min b d, lt_min hab hd, ?_⟩
  intro t ht
  have h : t ∈ Ico a b := ⟨ht.1, (lt_min_iff.mp ht.2).1⟩
  exact (hw t h).eq_of_position (hv t h) (hx t ⟨ht.1, (lt_min_iff.mp ht.2).2⟩)

/-- Equation (1.4) in the original parametrization. -/
theorem SolvesAt.normal_motion (hw : SolvesAt k φ W t) (hkn : k ≤ n) (y : Directions n) :
    HasDerivAt (fun r => (W r).X y)
      (speed (area n) k (W t).p (fun u => φ u.val) ((W t).ν y) • ((W t).ν y).val) t := by
  have h := hw.regular.derivative.self_of_nhds y
  rw [hw.motion] at h
  rw [Embedding.normal_velocity_eq hkn hw.density (hw.radii y)]
  exact h

theorem SolvesAt.strictConvex (h : SolvesAt k φ W t) :
    StrictConvex ℝ (body (W t)) := by
  let s := Embedding.support (W t).X
  intro x hx y hy hne a b ha hb hab
  refine (Approximation.mem_interior_iff s.continuous).mpr ?_
  intro u
  rw [Homotopy.gap, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  apply sub_pos.mpr
  have hm : a * s u + b * s u = s u := by rw [← add_mul, hab, one_mul]
  rcases (hx u).eq_or_lt with he | hlt
  · have hlt : ⟪y,u.val⟫ < s u := (hy u).lt_of_ne fun hf =>
      hne (eq_of_supporting_plane h.density hx hy u he hf)
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left he.le ha.le)
      (mul_lt_mul_of_pos_left hlt hb)).trans_eq hm
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
      (mul_le_mul_of_nonneg_left (hy u) hb.le)).trans_eq hm

end ChristoffelMinkowski.Continuation
