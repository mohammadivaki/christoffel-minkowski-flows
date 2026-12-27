module

public import ChristoffelMinkowski.LocalFlow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Signed distance near a moving hypersurface

The normal is the gradient of the signed distance. Its spatial
differential on the hypersurface has the principal curvatures as
eigenvalues, with the remaining eigenvalue equal to zero.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical

open Continuation

structure DistanceTube {n : ℕ} (W : ℝ → Slice n) (t : ℝ) (y : Directions n) where
  d : ℝ → Ambient n → ℝ
  N : ℝ → Ambient n → Ambient n
  smooth : ContDiffAt ℝ ∞ N.uncurry (t,(W t).X y)
  distance : ∀ᶠ x in 𝓝 ((W t).X y),
    fderiv ℝ (d t) x = innerSL ℝ (N t x) ∧ DifferentiableAt ℝ (d t) x ∧
    ⟪N t x, N t x⟫ = 1 ∧ (d t x = 0 → ∃ z, (W t).X z = x)
  surface : ∀ᶠ p : ℝ × Directions n in 𝓝 (t,y),
    d p.1 ((W p.1).X p.2) = 0 ∧ N p.1 ((W p.1).X p.2) = ((W p.1).ν p.2).val ∧
    ∃ a : Fin n → Ambient n, (∀ i, ⟪N p.1 ((W p.1).X p.2), a i⟫ = 0) ∧
      (∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0) ∧
      ∀ i, fderiv ℝ (N p.1) ((W p.1).X p.2) (a i) = (W p.1).κ p.2 i • a i

end ChristoffelMinkowski.Spherical
