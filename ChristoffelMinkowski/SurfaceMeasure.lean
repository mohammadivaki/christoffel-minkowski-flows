module

public import ChristoffelMinkowski.SurfaceVariation
public import ChristoffelMinkowski.SurfaceScale

/-!
# The Minkowski problem, (1.6) and (1.7)

The minimizer has volume one. Multiplying it by the nth root
of J(K)/(n+1) recovers the prescribed surface area measure.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)} [IsFiniteMeasure μ]

theorem scale_minimizer (hn : 0 < n) (hh : Hemispheres μ)
    (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hw : quermassintegralMixed 0 K = 1) (h : IsMinOn (energy 0 μ) {L | Full L} K) :
    ∃ a : ℝ, 0 < a ∧ a ^ n = J μ K / ((n:ℝ)+1) ∧ areaMeasure n (a • K) = μ := by
  let c := J μ K / ((n:ℝ)+1)
  have hc : 0 < c := div_pos (J_positive h₀ hh) (by positivity)
  let a := c ^ (n:ℝ)⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos hc _
  have he : a ^ n = c := Real.rpow_inv_natCast_pow hc.le hn.ne'
  refine ⟨a,ha,he,?_⟩
  apply ConvexBody.measure_eq_of_integral_innerSupportFun_eq
  intro L
  have hs := area_measure_scale ha.le (Nat.zero_le n) K
  rw [Nat.sub_zero,he] at hs
  rw [hs,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
  exact (first_variation_minimum h₀ hw h (Convex.continuous_innerSupportFun_sphere L)).symm

/-- Both necessity and sufficiency, for arbitrary finite Borel measures. -/
theorem minkowski_iff (hn : 0 < n) :
    (∃ K : ConvexBody (Ambient n), Full K ∧ areaMeasure n K = μ) ↔
      (∫ u : Directions n, u.val ∂μ) = 0 ∧
        ∀ v : Directions n, 0 < μ {u : Directions n | 0 < ⟪u.val,v.val⟫} := by
  constructor
  · rintro ⟨K,hK,rfl⟩
    exact necessary hK
  · rintro ⟨hm,hh⟩
    obtain ⟨K,h₀,hw,h⟩ := exists_interior_minimum hn hm hh
    obtain ⟨a,ha,_,he⟩ := scale_minimizer hn hh h₀ hw h
    exact ⟨a • K,(full_of_volume_one hw).smul ha,he⟩

end ChristoffelMinkowski.Introduction
