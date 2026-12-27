module

public import ChristoffelMinkowski.SurfaceMoment

/-!
# Reduction to the class K′ in Section 1

Translation leaves the numerator unchanged by (1.6). Dilation
multiplies the numerator and the denominator by the same factor.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)} [IsFiniteMeasure μ]

/-- The normalized class in Section 1. -/
def normalized (i : ℕ) (μ : Measure (Directions n)) : Set (ConvexBody (Ambient n)) :=
  {L | Full L ∧ quermassintegralMixed i L = 1 ∧ L.steinerPoint = 0 ∧
    energy i μ L ≤ energy i μ (closedUnitBall _)}

theorem Full.smul (hK : Full K) {a : ℝ} (ha : 0 < a) : Full (a • K) := by
  rwa [Full,coe_smul,interior_smul₀ ha.ne',smul_set_nonempty]

theorem Full.vadd (hK : Full K) (x : Ambient n) : Full (x +ᵥ K) := by
  rwa [Full,coe_vadd,interior_vadd,vadd_set_nonempty]

theorem full_ball (n : ℕ) : Full (closedUnitBall (Ambient n)) := by
  rw [Full,coe_closedUnitBall]
  exact ⟨0,ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩

omit [IsFiniteMeasure μ] in
theorem energy_one (μ : Measure (Directions n)) (hw : quermassintegralMixed i K = 1) :
    energy i μ K = J μ K := by
  rw [energy,hw,Real.one_rpow,div_one]
  rfl

theorem Balanced.energy_vadd (hm : Balanced μ) (i : ℕ) (x : Ambient n)
    (K : ConvexBody (Ambient n)) : energy i μ (x +ᵥ K) = energy i μ K := by
  unfold energy
  rw [quermassintegralMixed_vadd]
  exact congrArg (· / _) (hm.J_vadd x K)

/-- Every body has a translate of a dilate with the required
quermassintegral and Steiner point, at the same value of the energy. -/
theorem normalize (hm : Balanced μ) (hi : i < n) (hK : Full K) :
    ∃ (L : ConvexBody (Ambient n)) (a : ℝ) (x : Ambient n),
      0 < a ∧ L = x +ᵥ (a • K) ∧ Full L ∧ quermassintegralMixed i L = 1 ∧
        L.steinerPoint = 0 ∧ energy i μ L = energy i μ K := by
  let a := (quermassintegralMixed i K ^ (1 / ((n+1-i : ℕ) : ℝ)))⁻¹
  have hp := quermassintegralMixed_pos_of_nonempty_interior i hK
  have ha : 0 < a := inv_pos.mpr (Real.rpow_pos_of_pos hp _)
  have hw : quermassintegralMixed i (a • K) = 1 := by
    rw [quermassintegralMixed_smul (by omega) ha.le]
    unfold a
    rw [inv_pow,one_div,Real.rpow_inv_natCast_pow hp.le (by omega),inv_mul_cancel₀ hp.ne']
  let x := -(a • K).steinerPoint
  refine ⟨_,a,x,ha,rfl,(hK.smul ha).vadd x,by rw [quermassintegralMixed_vadd,hw],?_,?_⟩
  · rw [vadd_eq_singleton_add,steinerPoint_singleton_add,show x = _ from rfl,neg_add_cancel]
  · rw [hm.energy_vadd,energy_one μ hw,J_smul ha.le]
    exact (div_eq_inv_mul _ _).symm

theorem normalized_nonempty (hm : Balanced μ) (hi : i < n) :
    (normalized i μ).Nonempty := by
  obtain ⟨L,_,_,_,_,hL,hw,hs,he⟩ := normalize hm hi (full_ball n)
  exact ⟨L,hL,hw,hs,he.le⟩

theorem minimum_normalized_iff (hm : Balanced μ) (hi : i < n)
    (hK : K ∈ normalized i μ) :
    IsMinOn (J μ) (normalized i μ) K ↔ IsMinOn (energy i μ) {L | Full L} K := by
  rw [isMinOn_iff,isMinOn_iff]
  constructor
  · intro h L hL
    by_cases hle : energy i μ L ≤ energy i μ (closedUnitBall _)
    · obtain ⟨M,_,_,_,_,hM,hw,hs,he⟩ := normalize hm hi (show Full L from hL)
      rw [← he,energy_one μ hw,energy_one μ hK.2.1]
      exact h M ⟨hM,hw,hs,he.le.trans hle⟩
    · exact hK.2.2.2.trans (le_of_not_ge hle)
  · intro h L hL
    rw [← energy_one μ hK.2.1,← energy_one μ hL.2.1]
    exact h L hL.1

end ChristoffelMinkowski.Introduction
