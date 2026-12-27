module

public import ChristoffelMinkowski.SmoothArea
public import ChristoffelMinkowski.MixedMinimum
public import ChristoffelMinkowski.Orbit

/-!
# Alexandrov–Fenchel–Jessen at the end of Section 6

Equal unnormalized densities yield equal area measures. By (1.5)
the two bodies are homothetic. Equality of Wₙ₋ₖ fixes the dilation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Introduction ConvexBody

variable {n k : ℕ}

theorem AFJ.of_area (hk : 0 < k) (hkn : k ≤ n) : AFJ n k := by
  intro B D hB hD he
  have ha : areaMeasure (n-(n-k)) (supportBody D) = areaMeasure (n-(n-k)) (supportBody B) := by
    rw [Nat.sub_sub_self hkn,areaMeasure_eq_withDensity D hD hkn,
      areaMeasure_eq_withDensity B hB hkn]
    simp only [he]
  obtain ⟨x,hx⟩ := solution_translate (i := n-k) (by omega)
    ⟨_,supportBody_inside D⟩ ⟨_,supportBody_inside B⟩ ha
  refine ⟨x,fun u => ?_⟩
  rw [← supportBody_sphere D hD, ← supportBody_sphere B hB, hx,innerSupportFun_vadd,add_comm]

end ChristoffelMinkowski.Spherical
