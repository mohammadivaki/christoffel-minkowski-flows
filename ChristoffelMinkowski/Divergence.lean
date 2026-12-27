module

public import ChristoffelMinkowski.Sphere
public import ChristoffelMinkowski.Variation
import Mathlib.Tactic.Ring

/-!
# Integration by parts in Lemma 4.1

In an orthonormal frame on the sphere the linearization of the area
density contracts the Newton tensor with the Hessian plus the function
times the metric. The divergence identity cited from Andrews and the
divergence theorem on the sphere are the geometric inputs.
-/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Spherical

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At each normal one can take a principal frame. The arrays p and dp
represent the Newton tensor and its covariant derivative, with the
derivative index first. The field div is the divergence of the vector
field with components y pⁱʲ ∇ⱼz, summed over j. Only this contraction
needs to be continuous across changes of frame. -/
structure NewtonTensor (S L : E →L[ℝ] C(Directions n, ℝ)) where
  frame : ∀ u : Directions n, OrthonormalBasis (Fin n) ℝ (Tangent u)
  gradient : E → ∀ u : Directions n, Tangent u
  hessian : E → ∀ u : Directions n, Tangent u →L[ℝ] Tangent u →L[ℝ] ℝ
  p : Directions n → Fin n → Fin n → ℝ
  dp : Directions n → Fin n → Fin n → Fin n → ℝ
  symmetric : ∀ u i j, p u i j = p u j i
  divergence_free : ∀ u j, ∑ i, dp u i i j = 0
  linearization : ∀ z u, L z u = ∑ i, ∑ j, p u i j *
    (hessian z u (frame u i) (frame u j) + if i = j then S z u else 0)
  div : E → E → C(Directions n, ℝ)
  product_rule : ∀ y z u, div y z u = ∑ i, ∑ j,
    (⟪gradient y u, frame u i⟫ * p u i j * ⟪gradient z u, frame u j⟫ +
      S y u * dp u i i j * ⟪gradient z u, frame u j⟫ +
      S y u * p u i j * hessian z u (frame u i) (frame u j))
  stokes : ∀ y z, ∫ u, div y z u ∂area n = 0

namespace NewtonTensor

variable {S L : E →L[ℝ] C(Directions n, ℝ)} (N : NewtonTensor S L)

def grad (y : E) (u : Directions n) (i : Fin n) : ℝ :=
  ⟪N.gradient y u, N.frame u i⟫

def trace (u : Directions n) : ℝ := ∑ i, N.p u i i

def contraction (z : E) (u : Directions n) : ℝ :=
  ∑ i, ∑ j, N.p u i j * N.hessian z u (N.frame u i) (N.frame u j)

def gradientPair (y z : E) (u : Directions n) : ℝ :=
  ∑ i, ∑ j, N.grad y u i * N.p u i j * N.grad z u j

theorem gradientPair_comm (y z : E) (u : Directions n) :
    N.gradientPair y z u = N.gradientPair z y u := by
  unfold gradientPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [N.symmetric u i j]
  ring

/-- The metric term equals the trace of the Newton tensor. -/
theorem linearization_eq (z : E) (u : Directions n) :
    L z u = N.contraction z u + N.trace u * S z u := by
  rw [N.linearization]
  simp only [contraction, trace, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]

/-- The derivatives of the Newton tensor do not contribute. -/
theorem derivative_term (y z : E) (u : Directions n) :
    (∑ i, ∑ j, S y u * N.dp u i i j * N.grad z u j) = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, N.divergence_free, mul_zero, zero_mul]

theorem div_eq (y z : E) (u : Directions n) :
    N.div y z u = N.gradientPair y z u + S y u * N.contraction z u := by
  rw [N.product_rule]
  have h := N.derivative_term y z u
  unfold grad at h
  simp only [Finset.sum_add_distrib, h, add_zero, gradientPair, grad, contraction,
    Finset.mul_sum, mul_assoc (S y u) (N.p u _ _)]

/-- The gradient terms cancel by symmetry. The two trace terms agree
pointwise, including at a repeated principal radius. -/
theorem green_identity (y z : E) (u : Directions n) :
    S y u * L z u - S z u * L y u = N.div y z u - N.div z y u := by
  rw [N.div_eq, N.div_eq, N.gradientPair_comm, N.linearization_eq, N.linearization_eq]
  ring

include N in
/-- We prove symmetry of the first variation by integrating by parts on the sphere. -/
theorem symmetricVariation : SymmetricVariation (area n) S L := by
  intro y z
  unfold pairing
  have hi (a b : E) : Integrable (fun u => S a u * L b u) (area n) :=
    integrable_cont (area n) ((S a).continuous.mul (L b).continuous)
  have hd (a b : E) := integrable_cont (area n) (N.div a b).continuous
  rw [← sub_eq_zero, ← integral_sub (hi y z) (hi z y)]
  simp_rw [N.green_identity]
  rw [integral_sub (hd y z) (hd z y), N.stokes, N.stokes, sub_zero]

/-- In a principal frame the diagonal coefficients are the partial
derivatives of the elementary symmetric polynomial in the radii. -/
theorem principal_linearization {k : ℕ} {u : Directions n} {r : Fin n → ℝ}
    (hoff : ∀ i j, i ≠ j → N.p u i j = 0)
    (hdiag : ∀ i, N.p u i i = fderiv ℝ (pk k) r (Pi.single i 1)) (z : E) :
    L z u = fderiv ℝ (pk k) r
      (fun i => N.hessian z u (N.frame u i) (N.frame u i) + S z u) := by
  let v (i : Fin n) := N.hessian z u (N.frame u i) (N.frame u i) + S z u
  have he : (∑ i, v i • (Pi.single i 1 : Fin n → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change L z u = fderiv ℝ (pk k) r v
  rw [N.linearization, ← he, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i, hdiag, map_smul, smul_eq_mul, mul_comm]
  · simp [v]
  · intro j _ hji
    rw [hoff i j hji.symm, zero_mul]
  · simp

/-- At the support function itself the contraction is k times the density.
This is the factor k in the first variation in (4.1). -/
theorem radial_linearization {k : ℕ} {u : Directions n} {r : Fin n → ℝ}
    (hoff : ∀ i j, i ≠ j → N.p u i j = 0)
    (hdiag : ∀ i, N.p u i i = fderiv ℝ (pk k) r (Pi.single i 1)) (x : E)
    (hr : ∀ i, N.hessian x u (N.frame u i) (N.frame u i) + S x u = r i) :
    L x u = k * pk k r := by
  have ha : HasDerivAt (fun a : ℝ => a • r) r 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const r
  have hd : HasFDerivAt (pk k) (fderiv ℝ (pk k) r) ((1 : ℝ) • r) := by
    rw [one_smul]
    exact (differentiable_pk k r).hasFDerivAt
  have hp : HasDerivAt (fun a : ℝ => a ^ k * pk k r) (k * pk k r) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).pow k).mul_const (pk k r)
  rw [N.principal_linearization hoff hdiag, funext hr]
  exact ((hd.comp_hasDerivAt 1 ha).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a => (pk_scale k a r).symm)).unique hp

/-- The integration by parts step in (4.1) with density computed in a
principal frame. -/
theorem first_variation {k : ℕ} {r : Directions n → Fin n → ℝ}
    (hoff : ∀ u i j, i ≠ j → N.p u i j = 0)
    (hdiag : ∀ u i, N.p u i i = fderiv ℝ (pk k) (r u) (Pi.single i 1)) (x v : E)
    (hr : ∀ u i, N.hessian x u (N.frame u i) (N.frame u i) + S x u = r u i) :
    pairing (area n) (S x) (L v) = k * pairing (area n) (S v) (fun u => pk k (r u)) := by
  rw [N.symmetricVariation x v]
  have he : ⇑(L x) = fun u => (k : ℝ) * pk k (r u) :=
    funext fun u => N.radial_linearization (hoff u) (hdiag u) x (hr u)
  rw [he, pairing_scale]

end NewtonTensor
end ChristoffelMinkowski.Spherical
