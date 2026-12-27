module

public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

/-!
# The Steiner formula in Section 1

The ambient dimension is n + 1. In the mixed volume for Wᵢ(K) the
unit ball occurs i times. The area measure denoted by Sᵢ(K) in the
paper has degree n − i in K.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace ChristoffelMinkowski.Introduction

variable {n i : ℕ}

private theorem ball_pair {d j : ℕ} (hj : j ≤ d)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    Convex.mixedVolumePair j (closedUnitBall (EuclideanSpace ℝ (Fin d)) : Set _)
      (K : Set (EuclideanSpace ℝ (Fin d))) = quermassintegralMixed j K := by
  rw [Convex.mixedVolumePair_comm hj,Convex.mixedVolumePair_def,
    quermassintegralMixed_def,mixedVolume_eq_convex_mixedVolume]
  congr 1
  funext r
  by_cases h : r.val + j < d
  · simp [h,show r.val < d - j by omega]
  · simp [h,show ¬ r.val < d - j by omega]

variable (K L : ConvexBody (EuclideanSpace ℝ (Fin (n+1))))

/-- Steiner's polynomial for the outer parallel body. -/
theorem steiner_formula {t : ℝ} (ht : 0 ≤ t) :
    volume.real ((K + t • closedUnitBall _ : ConvexBody (EuclideanSpace ℝ (Fin (n+1)))) :
      Set (EuclideanSpace ℝ (Fin (n+1)))) =
      ∑ j ∈ Finset.range (n+2), ((n+1).choose j : ℝ) * quermassintegralMixed j K * t^j := by
  have h := Convex.volumeReal_smul_add_smul_eq_sum_choose_mul_mixedVolumePair
    (closedUnitBall _) K ht zero_le_one
  have h₁ : (1:ℝ) • K = K := SetLike.coe_injective (by rw [coe_smul,one_smul])
  rw [h₁,add_comm _ K] at h
  refine h.trans (Finset.sum_congr rfl fun j hj => ?_)
  rw [one_pow,mul_one,ball_pair (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),mul_right_comm]

theorem quermass_zero :
    quermassintegralMixed 0 K = volume.real (K : Set (EuclideanSpace ℝ (Fin (n+1)))) :=
  quermassintegralMixed_zero (by omega) K

theorem quermass_top :
    quermassintegralMixed (n+1) K = quermassintegralMixed (n+1)
      (closedUnitBall (EuclideanSpace ℝ (Fin (n+1)))) := by
  rw [quermassintegralMixed_self,quermassintegralMixed_self]

theorem quermass_top_volume :
    quermassintegralMixed (n+1) K = volume.real
      (closedBall (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := by
  rw [quermass_top,quermassintegralMixed_unitBall,unitBallVol_eq_closedBall]

/-- Total mass of the ordinary surface area measure. -/
theorem quermass_one :
    ((n:ℝ) + 1) * quermassintegralMixed 1 K = (areaMeasure n K).real univ := by
  rw [areaMeasure_real_univ (by omega) (by omega)]
  simp

/-- Integral representation of the mixed quermassintegral in the
indexing of Section 1. -/
theorem mixed_quermass_integral (hi : i ≤ n) :
    mixedQuermassintegral i K L = ((n:ℝ) + 1)⁻¹ *
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
        L.innerSupportFun u.val ∂areaMeasure (n-i) K := by
  have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure
    (i := n+1-i) (by omega) (by omega) K L
  rw [show n + 1 - (n + 1 - i) = i by omega,
    show n + 1 - i - 1 = n - i by omega,Nat.cast_add,Nat.cast_one] at h
  exact h

theorem area_measure_balance (i : ℕ) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1, u.val ∂areaMeasure (n-i) K = 0 :=
  integral_coe_areaMeasure_eq_zero _ K

end ChristoffelMinkowski.Introduction
