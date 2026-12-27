module

public import ChristoffelMinkowski.Stokes
public import ChristoffelMinkowski.Moment
public import ChristoffelMinkowski.GaussEmbedding

/-!
# The AFJ identity with a nonzero trace difference

In the second variation the additional term for unequal traces is
the square of their difference. We use the principal bases of the
support Hessians to keep track of the squared discrepancy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.AFJ

open Homotopy NewtonInequality

variable {n : ℕ} {B D : WeakLimit.Support (Ambient n) n}

namespace Trace

open Newton Matrix

def support (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :=
  B.s u.val - D.s u.val

def diff (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :=
  pk 1 (B.radii u) - pk 1 (D.radii u)

def energy (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :=
  discrepancy (B.radii u) (D.radii u) (basis B u) (basis D u)

theorem support_cont (B D : WeakLimit.Support (Ambient n) n) : Continuous (support B D) :=
  continuous_iff_continuousAt.mpr fun u => ((B.smooth u).continuousAt.sub
    (D.smooth u).continuousAt).comp (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem diff_cont (B D : WeakLimit.Support (Ambient n) n) : Continuous (diff B D) :=
  ((continuous_pk 1).comp B.continuous_radii).sub ((continuous_pk 1).comp D.continuous_radii)

def variation (B D : WeakLimit.Support (Ambient n) n) : Variation B D 2 := by
  let Y := threeTests B D
  let h := stokes n
  refine ⟨restriction Y, linearization B Y h 1, data B Y h 1, data_hess B Y h 1,
    data_frame B Y h 1, data_off B Y h 1, data_diag B Y h 1, ?_, ?_, ?_, ?_⟩
  · intro u
    change 1 * B.s u.val + 0 * D.s u.val + 0 = _
    ring
  · intro u
    change 0 * B.s u.val + 1 * D.s u.val + 0 = _
    ring
  · intro u
    change 0 * B.s u.val + 0 * D.s u.val + 1 = _
    ring
  · intro u a b
    exact hess_symm (Y.smooth AFJ.unit) a b

theorem discrepancy_formula {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : Fin n → ℝ) (e f : OrthonormalBasis (Fin n) ℝ V) :
    discrepancy x y e f = (pk 1 x - pk 1 y)^2 +
      ((fderiv ℝ (pk 2) x (transition e f *ᵥ y) - fderiv ℝ (pk 2) x x) +
        (fderiv ℝ (pk 2) y (transition f e *ᵥ x) - fderiv ℝ (pk 2) y y)) := by
  have hp (e f : OrthonormalBasis (Fin n) ℝ V) (w : Fin n → ℝ) :
      pk 1 (transition e f *ᵥ w) = pk 1 w := by
    rw [pk_one,pk_one,sum_mulVec_of_mem_doublyStochastic (transition_stochastic e f)]
  simp_rw [discrepancy_split,dpk_two,hp]
  ring

theorem energy_formula (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    energy B D u = diff B D u ^ 2 +
      ((variation B D).difference u + (variation D B).difference u) := by
  let U := variation B D
  let V := variation D B
  rw [energy,discrepancy_formula,diff,Variation.difference,Variation.difference,
    U.mixed V,V.mixed U,U.radial_derivative,V.radial_derivative]
  rfl

theorem energy_cont (B D : WeakLimit.Support (Ambient n) n) : Continuous (energy B D) := by
  simp_rw [show energy B D = fun u => diff B D u ^ 2 +
      ((variation B D).difference u + (variation D B).difference u) from funext (energy_formula B D)]
  exact ((diff_cont B D).pow 2).add
    ((variation B D).difference_cont.add (variation D B).difference_cont)


theorem difference_integral (B D : WeakLimit.Support (Ambient n) n) :
    (∫ u, (variation B D).difference u ∂area n) =
      -((n:ℝ)-1) * ∫ u, support B D u * pk 1 (B.radii u) ∂area n := by
  let U := variation B D
  have hi (z : Test) := integrable_cont (area n) (U.L z).continuous
  have hc := (continuous_pk 1).comp B.continuous_radii
  have h₁ : Integrable (fun u => U.S first u * pk 1 (B.radii u)) (area n) :=
    integrable_cont (area n) ((U.S first).continuous.mul hc)
  have h₂ : Integrable (fun u => U.S second u * pk 1 (B.radii u)) (area n) :=
    integrable_cont (area n) ((U.S second).continuous.mul hc)
  unfold Variation.difference
  rw [integral_sub (hi second) (hi first),U.integral_two,U.integral_two]
  have hs : support B D = fun u => U.S first u - U.S second u := by
    funext u
    rw [support,U.left,U.right]
  simp only [hs,sub_mul,pairing]
  rw [integral_sub h₁ h₂]
  ring

theorem identity (B D : WeakLimit.Support (Ambient n) n) :
    (∫ u, energy B D u ∂area n) = (∫ u, diff B D u ^ 2 ∂area n) -
      ((n:ℝ)-1) * ∫ u, support B D u * diff B D u ∂area n := by
  have hi := integrable_cont (area n) (variation B D).difference_cont
  have hj := integrable_cont (area n) (variation D B).difference_cont
  have hh (A : WeakLimit.Support (Ambient n) n) :
      Integrable (fun u => support B D u * pk 1 (A.radii u)) (area n) :=
    integrable_cont (area n) ((support_cont B D).mul ((continuous_pk 1).comp A.continuous_radii))
  have hw : Integrable (fun u => diff B D u ^ 2) (area n) :=
    integrable_cont _ ((diff_cont B D).pow 2)
  have hv : Integrable (fun u => (variation B D).difference u +
      (variation D B).difference u) (area n) := hi.add hj
  simp_rw [energy_formula]
  rw [integral_add hw hv,
    integral_add hi hj,difference_integral,difference_integral]
  have hs : support D B = fun u => -(support B D u) := by
    funext u
    rw [support,support,neg_sub]
  simp only [hs,diff,neg_mul,mul_sub]
  rw [integral_neg,integral_sub (hh B) (hh D)]
  ring

end Trace
end ChristoffelMinkowski.Spherical.AFJ
