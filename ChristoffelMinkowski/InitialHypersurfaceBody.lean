module

public import ChristoffelMinkowski.StrictInitial
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Geometric initial data for Theorem 1.1

At a point of support, the second fundamental form evaluated on the
velocity of a curve is the negative second derivative of its height in
the supporting normal. By homogeneity it suffices to test unit speed
great circles on the parameter sphere.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Homotopy

variable {n : ℕ} {X : C(Directions n, Ambient n)} {K : Set (Ambient n)}
    {u y w : Directions n}

/-- Positive definiteness of the second fundamental form, expressed
in terms of the heights of the original parametrization. -/
def PositiveSecondForm (X : C(Directions n, Ambient n)) : Prop :=
  ∀ y u : Directions n, Embedding.Contact X u y →
    ∀ (v : Directions n) (ho : ⟪y.val,v.val⟫ = 0),
      deriv (deriv (fun t => ⟪X (circle y v ho t),u.val⟫)) 0 < 0

/-- A smooth embedding onto the boundary of a compact strictly convex
body with positive definite second fundamental form. -/
structure InitialHypersurface (X : C(Directions n, Ambient n)) : Prop where
  injective : Function.Injective X
  immersion : Immersed X
  boundary : ∃ K : Set (Ambient n), IsCompact K ∧ StrictConvex ℝ K ∧
    (interior K).Nonempty ∧ range X = frontier K
  positive : PositiveSecondForm X

namespace InitialHypersurface
open InnerProductSpace

theorem on_body (hk : IsCompact K) (hr : range X = frontier K) (y : Directions n) :
    X y ∈ K :=
  hk.isClosed.frontier_subset (hr ▸ mem_range_self y)

theorem supporting (h : InitialHypersurface X) (y : Directions n) :
    ∃ u, Embedding.Contact X u y := by
  obtain ⟨K,hk,hc,hi,hr⟩ := h.boundary
  have hx : X y ∈ frontier K := hr ▸ mem_range_self y
  obtain ⟨f,hf,hs⟩ := geometric_hahn_banach_of_nonempty_interior_point hc.convex hx.2 hi
  let v := (toDual ℝ (Ambient n)).symm f
  have hv : v ≠ 0 := (map_ne_zero_iff _ (toDual ℝ (Ambient n)).symm.injective).mpr hf
  let u : Directions n := ⟨‖v‖⁻¹ • v, by simp [norm_smul,hv]⟩
  refine ⟨u,fun z => ?_⟩
  rw [real_inner_comm,real_inner_comm u.val (X y)]
  simp only [u,v,real_inner_smul_left,toDual_symm_apply]
  exact mul_le_mul_of_nonneg_left (hs _ (on_body hk hr z)) (by positivity)

theorem height_below_max {x : Ambient n} (hx : x ∈ interior K)
    (u : Directions n) : ∃ z ∈ K, ⟪x,u.val⟫ < ⟪z,u.val⟫ := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  refine ⟨x + (ε / 2) • u.val,he ?_,?_⟩
  · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_eq_abs,abs_of_pos (half_pos hε),mul_one]
    exact half_lt_self hε
  · simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,one_pow,mul_one]
    exact lt_add_of_pos_right _ (half_pos hε)

theorem maximum_on_body (hk : IsCompact K) (hr : range X = frontier K)
    (ho : Embedding.Contact X u y) :
    ∀ z ∈ K, ⟪z,u.val⟫ ≤ ⟪X y,u.val⟫ := by
  obtain ⟨p,hp,hm⟩ := hk.exists_isMaxOn ⟨_,on_body hk hr y⟩
    (continuous_id.inner (continuous_const (y := u.val)) (𝕜 := ℝ)).continuousOn
  have hf : p ∈ frontier K := by
    refine ⟨subset_closure hp,fun hi => ?_⟩
    obtain ⟨z,hz,hz'⟩ := height_below_max hi u
    exact hz'.not_ge (hm hz)
  rw [← hr] at hf
  obtain ⟨w,rfl⟩ := hf
  exact fun _ hz => (hm hz).trans (ho w)

theorem strict_maximum (h : InitialHypersurface X) (ho : Embedding.Contact X u y)
    (z : Directions n) (hz : z ≠ y) : ⟪X z,u.val⟫ < ⟪X y,u.val⟫ := by
  obtain ⟨K,hk,hc,_,hr⟩ := h.boundary
  have hm := maximum_on_body hk hr ho
  apply (ho z).lt_of_ne
  intro he
  have hi := hc (on_body hk hr z) (on_body hk hr y) (h.injective.ne hz)
    (show (0:ℝ) < 1 / 2 by norm_num) (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)
  obtain ⟨p,hp,hp'⟩ := height_below_max hi u
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,he] at hp'
  linarith only [hm p hp,hp']

end InitialHypersurface

end ChristoffelMinkowski.Spherical
