module

public import ChristoffelMinkowski.ZhangBody
public import ChristoffelMinkowski.ZhangPolarBoundary

/-!
# Zhang's neighborhood theorem in terms of the boundary

The support and boundary criteria describe the same class. We can
therefore state the local prescription theorem of pp. 2376–2377 with
the Hölder and curvature conditions imposed on the boundary.
-/

@[expose] public section
noncomputable section

open Set Metric
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical ConvexBody

variable {n k : ℕ} {α : ℝ} {K : ConvexBody (Ambient n)} {p : Directions n → ℝ}

theorem bodyClass_iff_gauge_boundary (hα : 0 < α) (ha : α < 1) :
    BodyClass α K ↔ GaugeBoundary α K :=
  bodyClass_iff.trans (admissible_iff_gauge_boundary hα ha)

/-- For an origin-symmetric strictly convex body of class $C^{2,\alpha}_+$,
every sufficiently close even density in $C^\alpha$ is prescribed by a
unique body in the same class. -/
theorem boundary_neighborhood (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hK : GaugeBoundary α K) (hp : Prescribes k K p) :
    ∃ B > 0, ∀ q : Directions n → ℝ, Even q → Control α B (q-p) →
      ∃! L : ConvexBody (Ambient n), GaugeBoundary α L ∧ Prescribes k L q := by
  simp_rw [← bodyClass_iff_gauge_boundary hα ha]
  exact neighborhood hk hkn hα ha ((bodyClass_iff_gauge_boundary hα ha).mpr hK) hp

end ChristoffelMinkowski.Zhang
