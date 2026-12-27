module

public import ChristoffelMinkowski.NewtonParabolic
public import ChristoffelMinkowski.SmoothArea
public import ChristoffelMinkowski.MixedMinimum

/-!
# The local prescription problem for even data in the introduction

We use homogeneous extensions of degree one and the unnormalized
elementary symmetric polynomial. On the unit sphere, the Euclidean
Hessian of the extension has a radial zero eigenvalue. Its restriction
to the tangent space is the spherical Hessian plus the metric term.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}


abbrev Mat (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

/-- An even function homogeneous of degree one and of class C² off the origin. -/
structure Regular (f : Ambient n → ℝ) : Prop where
  even : ∀ x, f (-x) = f x
  hom : ∀ (a : ℝ), 0 ≤ a → ∀ x, f (a • x) = a * f x
  c2 : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 f x

/-- Positivity of the support and of its radius form. -/
structure Positive (f : Ambient n → ℝ) : Prop where
  value : ∀ u : Directions n, 0 < f u.val
  tangent : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 →
    0 < fderiv ℝ (fderiv ℝ f) u.val v.val v.val

/-- A common bound for the uniform norm and the Hölder seminorm. -/
structure Control {E : Type*} [NormedAddCommGroup E] (α C : ℝ) (F : Directions n → E) : Prop where
  bound : ∀ u, ‖F u‖ ≤ C
  holder : ∀ u v, ‖F u - F v‖ ≤ C * ‖u.val - v.val‖ ^ α

/-- A bound in C^{2,α}, using the chordal distance on the unit sphere. -/
structure Bound (α C : ℝ) (f : Ambient n → ℝ) : Prop extends Regular f where
  value : ∀ u : Directions n, ‖f u.val‖ ≤ C
  gradient : ∀ u : Directions n, ‖fderiv ℝ f u.val‖ ≤ C
  hessian : Control α C (fun u : Directions n => hessianMatrix f u.val)

def P (k : ℕ) (f : Ambient n → ℝ) (u : Directions n) : ℝ :=
  elemSymmMatrix k (hessianMatrix f u.val)

/-- Linearization of the density at f in the direction g. -/
def D (k : ℕ) (f g : Ambient n → ℝ) (u : Directions n) : ℝ :=
  fderiv ℝ (elemSymmMatrix (N := n+1) k) (hessianMatrix f u.val) (hessianMatrix g u.val)

/-- Evenness of data on the sphere. -/
def Even (p : Directions n → ℝ) := ∀ u, p (-u) = p u

end ChristoffelMinkowski.Zhang
