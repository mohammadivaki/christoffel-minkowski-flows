module

public import ChristoffelMinkowski.CabreShape
public import ChristoffelMinkowski.SchauderSpatialStep

/-!
# Bilinear forms in the spatial jet

We let the operator depend on the symmetric part of the Hessian.
For the Hessian of a smooth function the resulting bilinear form
is its second Fréchet derivative.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

abbrev Form (n : ℕ) := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ

def raw (n : ℕ) : MatField (n+1) →L[ℝ] Form n :=
  ∑ i, ∑ j, (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).smulRight
    ((EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j))

theorem raw_apply (A : MatField (n+1)) (v w : Ambient n) :
    raw n A v w = ∑ i, ∑ j, A i j * (v i * w j) := by
  simp only [raw,sum_apply,ContinuousLinearMap.smulRight_apply,smul_apply,smul_eq_mul]
  rfl

def sym (n : ℕ) : MatField (n+1) →L[ℝ] Form n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => (2 : ℝ)⁻¹ • (raw n A + (raw n A).flip)
    map_add' := by
      intro A B
      ext v w
      simp only [map_add,smul_apply,add_apply,ContinuousLinearMap.flip_apply,smul_eq_mul]
      ring
    map_smul' := by
      intro c A
      ext v w
      simp only [map_smul,smul_apply,add_apply,ContinuousLinearMap.flip_apply,smul_eq_mul,
        RingHom.id_apply]
      ring }

theorem sym_apply (A : MatField (n+1)) (v w : Ambient n) :
    sym n A v w = (2 : ℝ)⁻¹ * (raw n A v w + raw n A w v) := rfl

theorem sym_single (i j : Fin (n+1)) (v : Ambient n) :
    sym n (Matrix.single i j 1) v v = v i * v j := by
  rw [sym_apply,raw_apply]
  simp [Matrix.single_apply,ite_mul,ite_and]
  ring

theorem raw_hessian (f : Ambient n → ℝ) (p v w : Ambient n) :
    raw n (hessianMatrix f p) v w = fderiv ℝ (fderiv ℝ f) p v w := by
  conv_rhs => rw [← Parabolic.single_sum v,← Parabolic.single_sum w]
  simp only [raw_apply,hessianMatrix_apply,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem sym_hessian {f : Ambient n → ℝ} {p : Ambient n} (hf : ContDiffAt ℝ ∞ f p)
    (v w : Ambient n) :
    sym n (hessianMatrix f p) v w = fderiv ℝ (fderiv ℝ f) p v w := by
  rw [sym_apply,raw_hessian,raw_hessian,hf.isSymmSndFDerivAt (by simp) w v]
  ring

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
