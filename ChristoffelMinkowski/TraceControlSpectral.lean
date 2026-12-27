module

public import ChristoffelMinkowski.TraceControlVariation

/-!
# Squared discrepancy of the inverse Gauss differentials

We evaluate the difference on a principal basis of the second support
and expand its squared norm in the principal basis of the first.
Summing gives the discrepancy in the second variation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.AFJ

open Homotopy NewtonInequality

variable {n : ℕ} {B D : WeakLimit.Support (Ambient n) n}

namespace Trace

open Newton

def gauss (B D : WeakLimit.Support (Ambient n) n) (x : Ambient n) :=
  B.gauss x - D.gauss x

theorem gauss_smooth (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    ContDiffAt ℝ ∞ (gauss B D) u.val :=
  (B.gauss_smooth u).sub (D.gauss_smooth u)

theorem gauss_cont (B D : WeakLimit.Support (Ambient n) n) :
    Continuous (fun u : Directions n => gauss B D u.val) :=
  continuous_iff_continuousAt.mpr fun u => (gauss_smooth B D u).continuousAt.comp
    (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem gauss_inner (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    ⟪gauss B D u.val,u.val⟫ = support B D u := by
  rw [gauss,inner_sub_left,B.gauss_normal,D.gauss_normal,support]

theorem gauss_derivative (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) (v : Tangent u) :
    fderiv ℝ (gauss B D) u.val v.val = (B.dGauss u v - D.dGauss u v).val := by
  change fderiv ℝ (B.gauss - D.gauss) u.val v.val = _
  rw [fderiv_sub ((B.gauss_smooth u).differentiableAt (by simp))
    ((D.gauss_smooth u).differentiableAt (by simp))]
  rfl

theorem energy_basis (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    (∑ j, ‖fderiv ℝ (gauss B D) u.val (basis D u j).val‖^2) = energy B D u := by
  rw [energy,discrepancy,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gauss_derivative]
  change ‖B.dGauss u (basis D u j) - D.dGauss u (basis D u j)‖^2 = _
  rw [← (basis B u).sum_sq_inner_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sub_right,B.dGauss_component,D.dGauss_eigen,real_inner_smul_right,
    transition,Matrix.of_apply,real_inner_comm (basis B u i) (basis D u j)]
  ring

abbrev axes (n : ℕ) := EuclideanSpace.basisFun (Fin (n+1)) ℝ

def coord (i : Fin (n+1)) : Ambient n →L[ℝ] ℝ := (toDual ℝ _) (axes n i)

theorem coords_sq (v : Ambient n) : (∑ i, (coord i v)^2) = ‖v‖^2 :=
  (axes n).sum_sq_inner_right v

theorem coord_gauss_smooth (B D : WeakLimit.Support (Ambient n) n) (i : Fin (n+1))
    (u : Directions n) : ContDiffAt ℝ ∞ (coord i ∘ gauss B D) u.val :=
  (coord i).contDiff.contDiffAt.comp _ (gauss_smooth B D u)

theorem coord_gauss_deriv (B D : WeakLimit.Support (Ambient n) n) (i : Fin (n+1))
    (u : Directions n) (v : Ambient n) :
    fderiv ℝ (coord i ∘ gauss B D) u.val v = coord i (fderiv ℝ (gauss B D) u.val v) := by
  rw [((coord i).hasFDerivAt.comp u.val
    ((gauss_smooth B D u).differentiableAt (by simp)).hasFDerivAt).fderiv]
  rfl

theorem energy_sum (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    (∑ i, ∑ j, (fderiv ℝ (coord i ∘ gauss B D) u.val (basis D u j).val)^2) =
      energy B D u := by
  rw [Finset.sum_comm]
  simp only [coord_gauss_deriv,coords_sq,energy_basis]

end Trace
end ChristoffelMinkowski.Spherical.AFJ
