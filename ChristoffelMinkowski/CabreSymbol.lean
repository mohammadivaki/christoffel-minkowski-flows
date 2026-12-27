module

public import ChristoffelMinkowski.CabreProjection

/-!
# The matrix of a supporting plane

In the orthonormal frame of the shape operator its linearization
is a weighted sum of directional second derivatives. We add the
radial second derivative, which vanishes for the degree zero extension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular

open Spherical Pinching TauCeti.PDE ChristoffelMinkowski.Parabolic
open RadialSlice FirstOrder

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {u y : Directions n} {p q v X N : Ambient n} {P : Continuation.Bounds}
    {a b : Fin n → Ambient n} {I : Set ℝ} {l L U B C K H β : ℝ}


variable {A : Mat n} {d : ℝ}

def inFrame (b : Fin n → Ambient n) (Q : Form n) : Mat n := fun i j => Q (b i) (b j)

theorem rotated_form (b : Fin n → Ambient n) (Q : Form n) (R : Square n) (i : Fin n) :
    Newton.diagonal (congruence Rᵀ (inFrame b Q)) i = Q (rotate b R i) (rotate b R i) := by
  rw [Newton.diagonal,congruence_apply,rotate,basis_apply]
  simp only [inFrame,map_sum,map_smul,smul_eq_mul,sum_apply,smul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem symbol (hB : Bounds n k P.ε l L) (hA : A ∈ cone P.ε n)
    (hX : ‖X‖ = 1) (hc : cosine P ≤ ⟪X,N⟫)
    (hb : Newton.Frame N b)
    (hd : d ∈ Icc (cosine P / 4 / P.D^2) (4 / (2 * P.δ)^2)) :
    ∃ B : M (n+1), Coefficients (lam P l) (max (lam P l) (Lam P L)) 0 B 0 ∧
      ∀ (f : Ambient n → ℝ) (p : Ambient n),
      contract B (hessianMatrix f p) =
        fderiv ℝ (fderiv ℝ f) p X X +
        d * fderiv ℝ (matrixSpeed k) A (inFrame b (fderiv ℝ (fderiv ℝ f) p)) := by
  obtain ⟨R,x,hR,hx⟩ := hA
  refine ⟨_,lift_coefficients hB.lower hB.upper hX hc hb hR.left_orthogonal
    (hB.entry x hx) hd,fun f p => ?_⟩
  rw [lift_contract,hR.derivative hx.1,derivative_sum,Finset.mul_sum]
  simp only [hessian_quad,rotated_form,mul_assoc]

theorem contract_neg (B : M (n+1)) (f : Ambient n → ℝ) (p : Ambient n) :
    contract B (hessianMatrix (-f) p) = -contract B (hessianMatrix f p) := by
  simp only [hessianMatrix_neg,contract,Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib]

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
