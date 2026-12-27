module

public import ChristoffelMinkowski.MotionExtension
public import ChristoffelMinkowski.Interior

/-!
# Radial projection from an interior point

Every ray from an interior point meets the boundary at a unique point.
The support function identifies its point of contact with a point of the
embedding. Thus radial projection parametrizes the entire hypersurface.
-/

public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {X : C(Directions n, Ambient n)} {ν : Directions n → Directions n}
    {p : Directions n → ℝ} {z : Ambient n}

/-- The outward normal makes an acute angle with the ray from z. -/
theorem radial_height (ho : Embedding.Outward X ν)
    (hz : z ∈ interior (Approximation.body (Embedding.support X))) (y : Directions n) :
    0 < ⟪X y - z, (ν y).val⟫ := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hg := (Approximation.mem_interior_iff (Embedding.support X).continuous).mp hz (ν y)
  rw [Homotopy.gap, Embedding.contact_value (ho.supporting y)] at hg
  rw [inner_sub_left]
  exact hg

/-- A positive multiple of a unit vector has that direction. -/
theorem directionOf_pos_smul {t : ℝ} (ht : 0 < t) (u : Directions n) :
    directionOf (t • u.val) = u := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply Subtype.ext
  rw [directionOf, dite_eq_right (smul_ne_zero ht.ne' hn)]
  change ‖t • u.val‖⁻¹ • (t • u.val) = u.val
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos ht,
    inv_smul_smul₀ ht.ne']

theorem norm_smul_directionOf (w : Ambient n) : ‖w‖ • (directionOf w).val = w := by
  by_cases hw : w = 0
  · simp [hw]
  rw [directionOf, dite_eq_right hw]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w

private theorem norm_le_of_direction (ho : Embedding.Outward X ν)
    (hz : z ∈ interior (Approximation.body (Embedding.support X))) {a b : Directions n}
    (h : directionOf (X a - z) = directionOf (X b - z)) :
    ‖X b - z‖ ≤ ‖X a - z‖ := by
  have hh (y : Directions n) :
      ‖X y - z‖ * ⟪(directionOf (X y - z)).val, (ν a).val⟫ = ⟪X y - z,(ν a).val⟫ := by
    rw [← real_inner_smul_left, norm_smul_directionOf]
  have hpos : 0 < ⟪(directionOf (X a - z)).val, (ν a).val⟫ :=
    pos_of_mul_pos_right ((radial_height ho hz a).trans_eq (hh a).symm) (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hpos
  rw [hh a, h, hh b, inner_sub_left, inner_sub_left]
  exact sub_le_sub (ho.supporting a b) le_rfl

/-- Maximize the ray parameter subject to the supporting inequalities.
At its maximum one of those inequalities is an equality. -/
private theorem radial_contact (hp : Prescribed k (Embedding.support X) p)
    (hz : z ∈ interior (Approximation.body (Embedding.support X))) (v : Directions n) :
    ∃ (t : ℝ) (y : Directions n), 0 < t ∧ X y = z + t • v.val := by
  have : Nonempty (Directions n) := directions_nonempty _
  let s := Embedding.support X
  let R := s v - ⟪z, v.val⟫
  let f := fun t : ℝ => z + t • v.val
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have he : f 0 = z := by simp [f]
  have hR : 0 < R := (Approximation.mem_interior_iff s.continuous).mp hz v
  have hbound {t : ℝ} (ht : f t ∈ Approximation.body s) : t ≤ R := by
    have hu := ht v
    rw [show f t = z + t • v.val from rfl, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one] at hu
    exact le_sub_iff_add_le'.mpr hu
  let K := Icc 0 R ∩ f ⁻¹' Approximation.body s
  have hc : IsCompact K :=
    isCompact_Icc.inter_right ((Approximation.compact_body s.continuous).isClosed.preimage hf)
  have hzero : (0 : ℝ) ∈ K := ⟨⟨le_rfl, hR.le⟩,
    show f 0 ∈ Approximation.body s by rw [he]; exact interior_subset hz⟩
  obtain ⟨t, ht, hm⟩ := hc.exists_isMaxOn ⟨0, hzero⟩ continuous_id.continuousOn
  have hfront : f t ∉ interior (Approximation.body s) := by
    intro hi
    have hnear := (hf.continuousAt.eventually (isOpen_interior.mem_nhds hi)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi t))
    obtain ⟨a, ha, ha'⟩ := (hnear.and self_mem_nhdsWithin).exists
    have ha₀ : t < a := ha'
    have ham : f a ∈ Approximation.body s := interior_subset ha
    exact ha₀.not_ge (hm (a := a) ⟨⟨ht.1.1.trans ha₀.le, hbound ham⟩, ham⟩)
  have htpos := ht.1.1.lt_of_ne (by rintro rfl; exact hfront (he.symm ▸ hz))
  have hn := mt (Approximation.mem_interior_iff s.continuous (z := f t)).mpr hfront
  push Not at hn
  obtain ⟨u, hu⟩ := hn
  have hb : f t ∈ Approximation.body s := ht.2
  obtain ⟨y, hy⟩ := (Embedding.support_max X u).1
  have hy' : X y ∈ Approximation.body s := fun w =>
    (Embedding.support_max X w).2 (mem_range_self y)
  exact ⟨t, y, htpos, eq_of_supporting_plane hp hy' hb u hy
    (le_antisymm (hb u) (sub_nonpos.mp hu))⟩

/-- The radial projection of an embedded, strictly convex hypersurface
from any interior point is a bijection of the unit sphere. -/
theorem radial_bijective (ho : Embedding.Outward X ν) (hi : Function.Injective X)
    (hp : Prescribed k (Embedding.support X) p)
    (hz : z ∈ interior (Approximation.body (Embedding.support X))) :
    Function.Bijective (fun y => directionOf (X y - z)) := by
  constructor
  · intro a b hab
    have he := le_antisymm (norm_le_of_direction ho hz hab.symm) (norm_le_of_direction ho hz hab)
    change directionOf (X a - z) = directionOf (X b - z) at hab
    suffices h : X a - z = X b - z from hi (sub_left_inj.mp h)
    calc
      X a - z = ‖X a - z‖ • (directionOf (X a - z)).val := (norm_smul_directionOf _).symm
      _ = ‖X b - z‖ • (directionOf (X b - z)).val := by rw [he, hab]
      _ = X b - z := norm_smul_directionOf _
  · intro v
    obtain ⟨t, y, ht, he⟩ := radial_contact hp hz v
    exact ⟨y, by simp only [he, add_sub_cancel_left, directionOf_pos_smul ht]⟩

end ChristoffelMinkowski.Spherical
