module

public import ChristoffelMinkowski.FlowStatement
public import ChristoffelMinkowski.Theorem

/-!
# The prescribed density for weakly convex data
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

variable {n k : ℕ} {φ : Directions n → ℝ} {X : C(Directions n, Ambient n)}

/-- Corollary 1.2. The support s solves (1.1) with positive principal radii. -/
theorem corollary_1_2 (hk : 0 < k) (hkn : k < n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho) :
    ∃ (s : Directions n → ℝ) (K : Set (Ambient n)), Smooth s ∧ IsCompact K ∧
      StrictConvex ℝ K ∧ 0 ∈ interior K ∧ Support.IsSupport K s ∧
      (∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius s u v ho) ∧
      Prescribed k s φ := by
  have hw (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
      ∃ r ≥ 0, HasRadius u v ho (Approximation.root k (radial φ)) r := by
    have he : Approximation.root k (radial φ) = root k φ := by
      funext y
      simp only [Approximation.root,root,radial_val]
    rw [he]
    exact ⟨_,hc u v ho,root_radius k hs hp _ _ _⟩
  obtain ⟨D,hD⟩ := Spherical.corollary_1_2 hk hkn (smooth_iff.mp hs)
    (by simpa only [radial_val] using hp) (by simpa only [radial_val] using hm) hw
  refine ⟨fun u => D.s u.val,_,fun u => ⟨D.s,D.smooth u,Eventually.of_forall fun _ => rfl⟩,
    hD.compact,hD.convex,hD.inside,hD.support,?_,?_⟩
  · intro u v ho
    obtain ⟨r,hr,he⟩ := D.strict_hessian hD.positive u v ho
    rw [radius_eq he]
    exact hr
  · simpa only [radial_val] using prescribed_of_solution hD.positive hD.density

end ChristoffelMinkowski.Paper
