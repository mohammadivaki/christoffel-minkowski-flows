module

public import ChristoffelMinkowski.QuermassVariation
public import ChristoffelMinkowski.QuermassSurface

/-!
# Quermassintegrals and area measures in Section 1

The first variation in the direction of the unit ball agrees with
the derivative of the parallel volume. For arbitrary directions the
same area measure represents all first variations of a fixed order.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace ChristoffelMinkowski.Introduction

variable {n i : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (n+1))))

theorem mixed_quermass_ball (i : ℕ) :
    mixedQuermassintegral i K (closedUnitBall _) = quermassintegralMixed (i+1) K := by
  rw [mixedQuermassintegral_def,quermassintegralMixed_def]
  simp only [Nat.add_assoc,ite_self]

/-- Right derivative of volume along the outer parallel bodies. -/
theorem parallel_volume_derivative
    (hi : (interior (K : Set (EuclideanSpace ℝ (Fin (n+1))))).Nonempty) :
    HasDerivWithinAt (fun t : ℝ => volume.real
      ((K + t • closedUnitBall _ : ConvexBody (EuclideanSpace ℝ (Fin (n+1)))) :
        Set (EuclideanSpace ℝ (Fin (n+1)))))
      (μHE[n] (frontier (K : Set (EuclideanSpace ℝ (Fin (n+1)))))).toReal (Ici 0) 0 := by
  have hh := quermass_first_variation K (closedUnitBall _) (Nat.zero_le n)
  simpa only [quermass_zero,mixed_quermass_ball,Nat.cast_zero,sub_zero,
    Nat.zero_add,quermass_surface_area K hi] using hh

/-- The area measure Sᵢ(K) is finite, has vanishing first moment,
and represents the normalized variation for every L. -/
theorem quermass_measure (hi : i ≤ n) :
    ∃ μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      μ = areaMeasure (n-i) K ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      (∫ u, u.val ∂μ) = 0 ∧
      ∀ L : ConvexBody (EuclideanSpace ℝ (Fin (n+1))),
        Tendsto (fun t : ℝ => ((n:ℝ)+1-i)⁻¹ *
          ((quermassintegralMixed i (K + t • L) - quermassintegralMixed i K) / t))
          (𝓝[>] (0:ℝ)) (𝓝 (mixedQuermassintegral i K L)) ∧
        mixedQuermassintegral i K L =
          ((n:ℝ)+1)⁻¹ * ∫ u, L.innerSupportFun u.val ∂μ :=
  ⟨_,rfl,inferInstance,inferInstance,area_measure_balance K i,fun L =>
    ⟨quermass_limit K L hi,mixed_quermass_integral K L hi⟩⟩

end ChristoffelMinkowski.Introduction
