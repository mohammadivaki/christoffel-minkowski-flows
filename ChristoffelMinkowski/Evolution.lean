module

public import ChristoffelMinkowski.Pinching
public import ChristoffelMinkowski.Radii
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Evolution equations in a principal frame

We compute the terms of Lemma 2.1 of Bryan, Ivaki and Scheuer at a fixed
point and time in an orthonormal frame of principal directions. Covariant
derivatives are taken before diagonalization. We use the Codazzi and Ricci
identities, the Gauss and Weingarten formulas, the variation (2.3) and the
chain rules for the curvature function. The frame is the one used for
Proposition 3.1 in the module Pinching.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace
open ChristoffelMinkowski.Pinching

namespace ChristoffelMinkowski.Evolution

variable {n k : ℕ} (A : Frame n)

def h (i j : Fin n) : ℝ := if i = j then A.κ i else 0

def h₂ (i j : Fin n) : ℝ := if i = j then (A.κ i)^2 else 0

def R (i j k l : Fin n) : ℝ := h A i l * h A j k - h A i k * h A j l

def traceSquare : ℝ := ∑ i, A.dF i * (A.κ i)^2

/-- The diagonal entries of the differential of a one-homogeneous speed. -/
def Euler : Prop := ∑ i, A.dF i * A.κ i = A.F

/-- Euler's identity for the curvature quotient in (1.8). -/
theorem euler_of_curvatureSpeed (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < A.κ i)
    (hF : A.F = curvatureSpeed k A.κ)
    (hd : ∀ i, A.dF i = fderiv ℝ (curvatureSpeed k) A.κ (Pi.single i 1)) :
    Euler A := by
  have he : (∑ i, A.κ i • (Pi.single i 1 : Fin n → ℝ)) = A.κ := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  unfold Euler
  rw [hF, ← curvatureSpeed_euler hk hkn hκ]
  conv_rhs => arg 2; rw [← he]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hd, map_smul, smul_eq_mul, mul_comm]

/-- Covariant derivatives of h. The last two indices of d₂ specify the
order of differentiation as in the paper. -/
structure Covariant where
  d₂ : Fin n → Fin n → Fin n → Fin n → ℝ
  codazzi : ∀ i m j, A.T i m j = A.T i j m
  swap : ∀ i j k l, d₂ i j k l = d₂ i k j l
  symm : ∀ i j k l, d₂ i j k l = d₂ j i k l
  ricci : ∀ k i l j, d₂ k i l j = d₂ k i j l +
    (∑ m, R A l j k m * h A m i) + (∑ m, R A l j i m * h A m k)

variable {A} (C : Covariant A)

/-- The Gauss and Ricci identities imply the commutator before contraction with the
linearization of F. -/
theorem Covariant.commute (i j l : Fin n) :
    C.d₂ l l i j = C.d₂ i j l l - A.κ l * h₂ A i j + A.κ l ^ 2 * h A i j := by
  rw [C.swap l l, C.ricci, C.swap l i j, C.symm l j, C.swap j l i, C.symm j i]
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hij : i = j
  · subst j
    by_cases hli : l = i
    · subst l
      simp [h, h₂, R]
      ring
    · simp [R, h, h₂, hli, Ne.symm hli]
      ring
  · by_cases hli : l = i
    · subst l
      simp [R, h, h₂, hij, Ne.symm hij]
    · by_cases hlj : l = j
      · subst l
        simp [R, h, h₂, hij, Ne.symm hij]
      · simp [R, h, h₂, hij, Ne.symm hij, hli, Ne.symm hlj]

theorem Covariant.contracted_commute (he : Euler A) (i j : Fin n) :
    (∑ l, A.dF l * C.d₂ l l i j) =
      (∑ l, A.dF l * C.d₂ i j l l) - A.F * h₂ A i j + traceSquare A * h A i j := by
  unfold Euler at he
  simp_rw [C.commute i j, mul_add, mul_sub, ← mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, he]
  rfl

variable (A)

def quadratic (i j : Fin n) : ℝ :=
  ∑ p, ∑ q, ∑ r, ∑ s, A.ddF p q r s * A.T p q i * A.T r s j

def gradF (m : Fin n) : ℝ := ∑ l, A.dF l * A.T l l m

def L (dt : ℝ) (H : Fin n → Fin n → ℝ) := dt - ∑ l, A.dF l * H l l

/-- The variation formula (2.3) for the mixed Weingarten tensor.
The arrays B and b denote the Hessians of F and of f composed with ν. -/
def Variation (dt B b : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, dt i j = -(A.μ * b i j - B i j) - (A.μ * A.f - A.F) * h₂ A i j

variable {A} {dt B b : Fin n → Fin n → ℝ}

/-- Equation (2.4) before substituting the Hessian of the anisotropy. -/
theorem weingarten_aux (he : Euler A) (hv : Variation A dt B b)
    (hc : ∀ i j, B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j)
    (i j : Fin n) :
    L A (dt i j) (C.d₂ i j) = traceSquare A * h A i j - A.μ * A.f * h₂ A i j +
      quadratic A i j - A.μ * b i j := by
  rw [L, hv, hc, C.contracted_commute he]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At the given normal ν, g and Q are the first and second differentials
of the zero-homogeneous extension of f. -/
structure Normal (A : Frame n) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  ν : E
  e : Fin n → E
  unit : ⟪ν, ν⟫ = 1
  tangent : ∀ i, ⟪ν, e i⟫ = 0
  orthogonal : ∀ i j, ⟪e i, e j⟫ = if i = j then 1 else 0
  g : E →L[ℝ] ℝ
  Q : E →L[ℝ] E →L[ℝ] ℝ
  radial : g ν = 0
  diagonal : ∀ i, Q (e i) (e i) = A.q i

namespace Normal

variable (N : Normal A E)

/-- The Weingarten equation. -/
def dν (i : Fin n) : E := A.κ i • N.e i

/-- Differentiate the Weingarten equation, using the Gauss formula for x. -/
def d₂ν (i j : Fin n) : E := (∑ m, A.T i m j • N.e m) - A.κ i • h A i j • N.ν

/-- Spatial derivative of the Weingarten equation. The jth coordinate
curve is parametrized by r. The hypothesis on the derivatives of the
frame vectors is the Gauss formula in geodesic coordinates. -/
theorem normal_second {e : ℝ → Fin n → E} {W : ℝ → Fin n → Fin n → ℝ}
    (i j : Fin n) (he : e 0 = N.e) (hw : W 0 = h A)
    (hGauss : ∀ m, HasDerivAt (fun r => e r m) ((-h A m j) • N.ν) 0)
    (hd : ∀ m, HasDerivAt (fun r => W r i m) (A.T i m j) 0) :
    HasDerivAt (fun r => ∑ m, W r i m • e r m) (N.d₂ν i j) 0 := by
  convert HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (hd m).fun_smul (hGauss m)) using 1
  rw [d₂ν, hw, he, Finset.sum_add_distrib, add_comm]
  by_cases hij : i = j
  · subst j
    simp [h, ite_smul, neg_smul, sub_eq_add_neg]
  · simp [h, ite_smul, neg_smul, hij]

def grad (i : Fin n) : ℝ := N.g (N.e i)

def hess (i j : Fin n) : ℝ := N.Q (N.e i) (N.e j)

/-- The chain rule for the Hessian on the hypersurface of f composed with ν. -/
def HessianRule (b : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, b i j = N.Q (N.dν i) (N.dν j) + N.g (N.d₂ν i j)

theorem hessian (C : Covariant A) (hb : N.HessianRule b) (i j : Fin n) :
    b i j = N.hess i j * A.κ i * A.κ j + ∑ m, N.grad m * A.T i j m := by
  rw [hb]
  simp only [dν, d₂ν, hess, grad, map_sub, map_sum, map_smul, N.radial, mul_zero,
    sub_zero, smul_apply, smul_eq_mul, C.codazzi i _ j]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-- The evolution of the metric from the differentiated normal motion.
Here e denotes the coordinate frame along the evolving embedding. -/
theorem metric {e : ℝ → Fin n → E} {t : ℝ} {a : Fin n → ℝ}
    (he : e t = N.e)
    (hd : ∀ i, HasDerivAt (fun r => e r i)
      (a i • N.ν + (A.μ * A.f - A.F) • N.dν i) t) (i j : Fin n) :
    HasDerivAt (fun r => ⟪e r i, e r j⟫) (2 * (A.μ * A.f - A.F) * h A i j) t := by
  convert (hd i).inner ℝ (hd j) using 1
  simp only [he, dν, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm N.ν (N.e i), N.tangent, N.orthogonal]
  by_cases hij : i = j
  · subst j
    simp [h]
    ring
  · simp [h, hij]

/-- The mixed tensor evolution of Lemma 2.1. -/
theorem weingarten (C : Covariant A) (he : Euler A) (hv : Variation A dt B b)
    (hc : ∀ i j, B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j)
    (hb : N.HessianRule b) (i j : Fin n) :
    L A (dt i j) (C.d₂ i j) = traceSquare A * h A i j - A.μ * A.f * h₂ A i j +
      quadratic A i j - A.μ * (N.hess i j * A.κ i * A.κ j) -
      A.μ * (∑ m, N.grad m * A.T i j m) := by
  rw [weingarten_aux C he hv hc, N.hessian C hb]
  ring

/-- A common contraction in the equations for F and the support function. -/
theorem contract (v : Fin n → ℝ) :
    (∑ i, A.dF i * ∑ m, v m * A.T i i m) = ∑ m, gradF A m * v m := by
  simp only [gradF, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring

theorem contracted_hessian (C : Covariant A) (hb : N.HessianRule b) :
    (∑ i, A.dF i * b i i) =
      (∑ i, A.dF i * A.q i * (A.κ i)^2) + ∑ m, gradF A m * N.grad m := by
  simp_rw [N.hessian C hb, mul_add, Finset.sum_add_distrib, contract, hess, N.diagonal]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Equation (2.1). The time chain rule uses the mixed Weingarten operator.
No derivative of the metric occurs in the contraction. -/
theorem curvature (C : Covariant A) (hv : Variation A dt B b) (hb : N.HessianRule b)
    {dFdt : ℝ} (hf : dFdt = ∑ i, A.dF i * dt i i) :
    L A dFdt B = traceSquare A * A.F - A.μ * traceSquare A * A.f -
      A.μ * (∑ i, A.dF i * A.q i * (A.κ i)^2) - A.μ * (∑ m, gradF A m * N.grad m) := by
  have he (i) : A.dF i * dt i i = A.dF i * B i i - A.μ * (A.dF i * b i i)
      + (A.F - A.μ * A.f) * (A.dF i * (A.κ i)^2) := by
    rw [hv]
    simp only [h₂, ite_true]
    ring
  simp_rw [L, hf, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, N.contracted_hessian C hb, traceSquare]
  ring

/-- The spatial gradient of the scalar normal speed. -/
def gradSpeed (i : Fin n) : ℝ := A.μ * N.g (N.dν i) - gradF A i

/-- Time variation of the support function at a fixed point of the parameter
manifold. The vector z is the position relative to an arbitrary fixed center. -/
theorem support_time {z ν : ℝ → E} {t : ℝ} (hn : ν t = N.ν)
    (hz : HasDerivAt z ((A.μ * A.f - A.F) • N.ν) t)
    (hd : HasDerivAt ν (-(∑ m, N.gradSpeed m • N.e m)) t) :
    HasDerivAt (fun r => ⟪z r, ν r⟫)
      (A.μ * A.f - A.F - ∑ m, N.gradSpeed m * ⟪z t, N.e m⟫) t := by
  convert hz.inner ℝ hd using 1
  rw [hn, real_inner_smul_left, N.unit, mul_one, inner_neg_right, inner_sum]
  simp only [real_inner_smul_right, sub_eq_add_neg, add_comm]

/-- The product rule for the first derivative of the support function. -/
theorem support_gradient (z : E) (i : Fin n) :
    ⟪N.e i, N.ν⟫ + ⟪z, N.dν i⟫ = A.κ i * ⟪z, N.e i⟫ := by
  rw [real_inner_comm, N.tangent, zero_add, dν, real_inner_smul_right]

/-- The product rule for the covariant Hessian of the support function,
with the Gauss formula for the position vector. -/
def supportHessian (z : E) (i j : Fin n) : ℝ :=
  ⟪(-h A i j) • N.ν, N.ν⟫ + ⟪N.e i, N.dν j⟫ + ⟪N.e j, N.dν i⟫ + ⟪z, N.d₂ν i j⟫

/-- Differentiate the product rule for the first spatial derivative along
the jth coordinate curve to recover the support Hessian. -/
theorem support_second {z ν e v : ℝ → E} (i j : Fin n)
    (hn : ν 0 = N.ν) (he : e 0 = N.e i) (hv : v 0 = N.dν i)
    (hz : HasDerivAt z (N.e j) 0)
    (hGauss : HasDerivAt e ((-h A i j) • N.ν) 0)
    (hd : HasDerivAt ν (N.dν j) 0)
    (hd₂ : HasDerivAt v (N.d₂ν i j) 0) :
    HasDerivAt (fun r => ⟪e r, ν r⟫ + ⟪z r, v r⟫) (N.supportHessian (z 0) i j) 0 := by
  convert (hGauss.inner ℝ hd).add (hz.inner ℝ hd₂) using 1
  rw [supportHessian, hn, he, hv]
  ring

theorem support_hessian (C : Covariant A) (z : E) (i j : Fin n) :
    N.supportHessian z i j =
      (∑ m, ⟪z, N.e m⟫ * A.T i j m) + h A i j - h₂ A i j * ⟪z, N.ν⟫ := by
  have hs : ⟪z, ∑ m, A.T i m j • N.e m⟫ = ∑ m, ⟪z, N.e m⟫ * A.T i j m := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [real_inner_smul_right, C.codazzi, mul_comm]
  simp only [supportHessian, dν, d₂ν, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right, hs, N.unit, N.orthogonal, h, h₂]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · simp [hij, Ne.symm hij]

/-- Equation (2.2), with no restriction on the choice of center. -/
theorem support (C : Covariant A) (he : Euler A) {z ν : ℝ → E} {t : ℝ}
    (hn : ν t = N.ν) (hz : HasDerivAt z ((A.μ * A.f - A.F) • N.ν) t)
    (hd : HasDerivAt ν (-(∑ m, N.gradSpeed m • N.e m)) t) :
    L A (deriv (fun r => ⟪z r, ν r⟫) t) (N.supportHessian (z t)) =
      traceSquare A * ⟪z t, ν t⟫ - 2 * A.F +
      A.μ * (A.f - ∑ m, ⟪z t, N.e m⟫ * N.grad m * A.κ m) := by
  have h₁ (m) : N.gradSpeed m * ⟪z t, N.e m⟫ =
      A.μ * (⟪z t, N.e m⟫ * N.grad m * A.κ m) - gradF A m * ⟪z t, N.e m⟫ := by
    rw [gradSpeed, dν, map_smul, smul_eq_mul, grad]
    ring
  have h₂' (i) : A.dF i * N.supportHessian (z t) i i =
      A.dF i * (∑ m, ⟪z t, N.e m⟫ * A.T i i m) + A.dF i * A.κ i -
      A.dF i * (A.κ i)^2 * ⟪z t, N.ν⟫ := by
    rw [N.support_hessian C]
    simp only [h, h₂, ite_true]
    ring
  unfold Euler at he
  rw [L, (N.support_time hn hz hd).deriv, hn]
  simp_rw [h₁, h₂', Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, contract, he, traceSquare]
  ring


/-- The diagonal equation in the principal frame, with the two terms
from the anisotropy separated. -/
theorem diagonal_evolution (C : Covariant A) (he : Euler A) (hv : Variation A dt B b)
    (hc : ∀ i j, B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j)
    (hb : N.HessianRule b) (i : Fin n) :
    L A (dt i i) (C.d₂ i i) = traceSquare A * A.κ i - A.μ * A.f * (A.κ i)^2 +
      A.secondDerivativeTerm i - A.μ * (A.q i * (A.κ i)^2) -
      A.μ * (∑ m, N.grad m * A.T i i m) := by
  rw [N.weingarten C he hv hc hb]
  simp only [h, h₂, ite_true, hess, N.diagonal, quadratic, Frame.secondDerivativeTerm]
  ring

/-- We trace the mixed tensor to compute the evolution of mean curvature. -/
theorem mean_curvature (C : Covariant A) (he : Euler A) (hv : Variation A dt B b)
    (hc : ∀ i j, B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j)
    (hb : N.HessianRule b) :
    (∑ i, L A (dt i i) (C.d₂ i i)) =
      traceSquare A * A.H - A.μ * A.f * (∑ i, (A.κ i)^2) +
      (∑ i, A.secondDerivativeTerm i) - A.μ * (∑ i, A.q i * (A.κ i)^2) -
      A.μ * (∑ m, N.grad m * (∑ i, A.T i i m)) := by
  simp_rw [N.diagonal_evolution C he hv hc hb, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Frame.H]
  rw [Finset.sum_comm (f := fun i m => N.grad m * A.T i i m)]
  simp_rw [← Finset.mul_sum]

end Normal

/-- At the given point the covariant tensor S is obtained by lowering the
index in the mixed tensor and subtracting ε H g. Metric compatibility
removes spatial derivatives of g. -/
def pinchingL (dt : Fin n → Fin n → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  L A (dt i i + 2 * (A.μ * A.f - A.F) * A.κ i * A.κ i -
      ε * (∑ j, dt j j) - ε * A.H * (2 * (A.μ * A.f - A.F) * A.κ i))
    (fun l m => C.d₂ i i l m - ε * (∑ j, C.d₂ j j l m))

theorem pinchingL_eq (ε : ℝ) (i : Fin n) :
    pinchingL C dt ε i = L A (dt i i) (C.d₂ i i) + 2 * (A.μ * A.f - A.F) * (A.κ i)^2 -
      ε * (∑ j, L A (dt j j) (C.d₂ j j)) - 2 * ε * A.H * (A.μ * A.f - A.F) * A.κ i := by
  have he (l) : A.dF l * (C.d₂ i i l l - ε * (∑ j, C.d₂ j j l l)) =
      A.dF l * C.d₂ i i l l - ε * (∑ j, A.dF l * C.d₂ j j l l) := by
    rw [← Finset.mul_sum]
    ring
  simp_rw [pinchingL, L, he, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j l => A.dF l * C.d₂ j j l l)]
  simp_rw [← Finset.mul_sum]
  ring

namespace Normal

variable (N : Normal A E)

/-- The evolution used in Proposition 3.1, with the drift retained. -/
theorem pinching (C : Covariant A) (he : Euler A) (hv : Variation A dt B b)
    (hc : ∀ i j, B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j)
    (hb : N.HessianRule b) (ε : ℝ) (i : Fin n) :
    pinchingL C dt ε i = A.reaction ε i + A.gradientTerm ε i -
      A.μ * (∑ m, N.grad m * (A.T i i m - ε * (∑ j, A.T j j m))) := by
  rw [pinchingL_eq, N.diagonal_evolution C he hv hc hb, N.mean_curvature C he hv hc hb]
  have hd (m) : N.grad m * (A.T i i m - ε * (∑ j, A.T j j m)) =
      N.grad m * A.T i i m - ε * (N.grad m * (∑ j, A.T j j m)) := by ring
  simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum, Frame.reaction, Frame.S,
    Frame.gradientTerm, traceSquare]
  ring

/-- The drift vanishes at a null eigenvector. The differential inequality
at a first contact therefore has the form used by the pinching argument. -/
theorem at_contact (C : Covariant A) (he : Euler A) (hv : Variation A dt B b)
    (hc : ∀ i j, B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j)
    (hb : N.HessianRule b) {ε : ℝ} {i : Fin n}
    (hg : ∀ m, A.T i i m = ε * (∑ j, A.T j j m))
    (hmax : ∀ Γ, pinchingL C dt ε i + 2 * A.correction ε i Γ ≤ 0) (Γ) :
    A.reaction ε i + A.gradientTerm ε i + 2 * A.correction ε i Γ ≤ 0 := by
  simpa only [N.pinching C he hv hc hb, hg, sub_self, mul_zero, Finset.sum_const_zero, sub_zero]
    using hmax Γ

end Normal

/-- The radial derivative vanishes for a zero-homogeneous extension. -/
theorem radial_eq_zero {ν : E} {f : E → ℝ} {g : E →L[ℝ] ℝ}
    (hd : HasFDerivAt f g ν) (h : ∀ r : ℝ, 0 < r → f (r • ν) = f ν) :
    g ν = 0 := by
  have hc : HasDerivAt (fun r : ℝ => r • ν) ν 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const ν
  have hf : HasFDerivAt f g ((1 : ℝ) • ν) := by simpa
  have he : HasDerivAt (fun r : ℝ => f (r • ν)) 0 1 := by
    refine (hasDerivAt_const _ (f ν)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    exact h r hr
  exact (hf.comp_hasDerivAt 1 hc).unique he

namespace Normal

variable (N : Normal A E)

/-- Differentiate the unit-length and tangency identities to find the
time derivative of the normal. -/
theorem normal_time {e : ℝ → Fin n → E} {ν : ℝ → E} {t : ℝ}
    (he : e t = N.e) (hn : ν t = N.ν)
    (horth : ∀ᶠ r in 𝓝 t, ⟪ν r, ν r⟫ = 1 ∧ ∀ i, ⟪ν r, e r i⟫ = 0)
    (hfull : ∀ v : E, ⟪v, N.ν⟫ = 0 → v = ∑ i, ⟪v, N.e i⟫ • N.e i)
    (hd : DifferentiableAt ℝ ν t)
    (ht : ∀ i, HasDerivAt (fun r => e r i)
      (N.gradSpeed i • N.ν + (A.μ * A.f - A.F) • N.dν i) t) :
    HasDerivAt ν (-(∑ m, N.gradSpeed m • N.e m)) t := by
  have hu : HasDerivAt (fun r => ⟪ν r, ν r⟫) 0 t :=
    (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq (horth.mono fun _ hr => hr.1)
  have heq := (hd.hasDerivAt.inner ℝ hd.hasDerivAt).unique hu
  rw [hn, real_inner_comm (deriv ν t) N.ν] at heq
  have hz : ⟪deriv ν t, N.ν⟫ = 0 := by linarith
  have hv (i) : ⟪deriv ν t, N.e i⟫ = - N.gradSpeed i := by
    have hu' : HasDerivAt (fun r => ⟪ν r, e r i⟫) 0 t :=
      (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq (horth.mono fun _ hr => hr.2 i)
    have hi := (hd.hasDerivAt.inner ℝ (ht i)).unique hu'
    simp only [he, hn, dν, inner_add_right, real_inner_smul_right,
      N.tangent, N.unit, mul_zero, mul_one, add_zero] at hi
    linarith
  have h := hfull _ hz
  simp_rw [hv, neg_smul, Finset.sum_neg_distrib] at h
  exact h ▸ hd.hasDerivAt

/-- The chain rule for f composed with ν along the jth coordinate curve.
The vector field v i j represents the ith derivative of ν along that curve.
The frame has vanishing connection coefficients at the point. -/
theorem hessianRule_of_derivatives {f : E → ℝ} {ν : Fin n → ℝ → E}
    {v : Fin n → Fin n → ℝ → E}
    (hn : ∀ j, ν j 0 = N.ν) (hv : ∀ i j, v i j 0 = N.dν i)
    (hd : ∀ j, HasDerivAt (ν j) (N.dν j) 0)
    (hd₂ : ∀ i j, HasDerivAt (v i j) (N.d₂ν i j) 0)
    (hg : HasFDerivAt f N.g N.ν)
    (hQ : HasFDerivAt (fderiv ℝ f) N.Q N.ν)
    (hs : ∀ x y, N.Q x y = N.Q y x)
    (hb : ∀ i j, HasDerivAt (fun r => fderiv ℝ f (ν j r) (v i j r)) (b i j) 0) :
    N.HessianRule b := by
  intro i j
  have hQ' : HasFDerivAt (fderiv ℝ f) N.Q (ν j 0) := (hn j).symm ▸ hQ
  have h := (hb i j).unique ((hQ'.comp_hasDerivAt 0 (hd j)).clm_apply (hd₂ i j))
  simpa only [Function.comp_apply, hn, hv, hg.fderiv, hs (N.dν j) (N.dν i)] using h

/-- Differentiate the Weingarten equation in time. We commute the time and
coordinate derivatives of the normal and differentiate the negative
gradient of the speed in space. Projection onto the tangent space
leads to (2.3), the variation cited from Gerhardt in the paper. -/
theorem variation {e : ℝ → Fin n → E} {W : ℝ → Fin n → Fin n → ℝ} {t : ℝ}
    (he : e t = N.e) (hw : W t = h A)
    (ht : ∀ i, HasDerivAt (fun r => e r i)
      (N.gradSpeed i • N.ν + (A.μ * A.f - A.F) • N.dν i) t)
    (hd : ∀ i j, HasDerivAt (fun r => W r i j) (dt i j) t)
    (hcomm : ∀ i, HasDerivAt (fun r => ∑ j, W r i j • e r j)
      ((A.κ i * N.gradSpeed i) • N.ν -
        ∑ j, (A.μ * b i j - B i j) • N.e j) t) :
    Variation A dt B b := by
  intro i j
  have H := (hcomm i).unique (HasDerivAt.fun_sum (u := Finset.univ)
    (fun m _ => (hd i m).fun_smul (ht m)))
  have htang := congrArg (fun z => ⟪z, N.e j⟫) H
  simp only [hw, he, dν, inner_sub_left, inner_add_left, sum_inner, real_inner_smul_left,
    N.tangent, N.orthogonal, mul_zero, zero_add, zero_sub, mul_ite, mul_one, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at htang
  by_cases hij : i = j
  · subst j
    simp only [h, h₂, ite_true] at htang ⊢
    rw [htang]
    ring
  · simp only [h, h₂, ite_eq_right hij, zero_mul, mul_zero, zero_add, sub_zero] at htang ⊢
    exact htang.symm

end Normal

/-- The matrix entries of the mixed tensor in a parallel frame. -/
abbrev Entries (n : ℕ) := Fin n → Fin n → ℝ

/-- The differentials of a curvature function in a principal frame. -/
structure SpeedDerivatives (A : Frame n) (F : Entries n → ℝ) where
  D : Entries n →L[ℝ] ℝ
  D₂ : Entries n →L[ℝ] Entries n →L[ℝ] ℝ
  first : HasFDerivAt F D (h A)
  second : HasFDerivAt (fderiv ℝ F) D₂ (h A)
  diagonal : ∀ M, D M = ∑ i, A.dF i * M i i
  components : ∀ M P, D₂ M P = ∑ p, ∑ q, ∑ r, ∑ s, A.ddF p q r s * P p q * M r s

namespace SpeedDerivatives

variable {F : Entries n → ℝ} (S : SpeedDerivatives A F)

include S in
/-- The time chain rule for the speed as a function of the Weingarten operator. -/
theorem time {W : ℝ → Entries n} {t : ℝ} (hw : W t = h A) (hd : HasDerivAt W dt t) :
    HasDerivAt (fun r => F (W r)) (∑ i, A.dF i * dt i i) t := by
  have hf : HasFDerivAt F S.D (W t) := hw.symm ▸ S.first
  rw [← S.diagonal]
  exact hf.comp_hasDerivAt t hd

include S in
/-- Spatial chain rule for the Hessian of the speed. Along the jth curve
W is the mixed tensor and U i j is its ith covariant derivative, both
written in a parallel frame. -/
theorem hessian (C : Covariant A)
    {W : Fin n → ℝ → Entries n} {U : Fin n → Fin n → ℝ → Entries n}
    (hw : ∀ j, W j 0 = h A) (hu : ∀ i j, U i j 0 = fun p q => A.T p q i)
    (hd : ∀ j, HasDerivAt (W j) (fun p q => A.T p q j) 0)
    (hd₂ : ∀ i j, HasDerivAt (U i j) (fun p q => C.d₂ p q i j) 0)
    (hB : ∀ i j, HasDerivAt (fun r => fderiv ℝ F (W j r) (U i j r)) (B i j) 0)
    (i j : Fin n) : B i j = (∑ l, A.dF l * C.d₂ l l i j) + quadratic A i j := by
  have hf : HasFDerivAt (fderiv ℝ F) S.D₂ (W j 0) := (hw j).symm ▸ S.second
  have he := (hB i j).unique ((hf.comp_hasDerivAt 0 (hd j)).clm_apply (hd₂ i j))
  simp only [Function.comp_apply, hw, hu, S.first.fderiv, S.diagonal, S.components] at he
  rw [he, add_comm]
  rfl

end SpeedDerivatives

/-- To use the pinching argument it suffices to apply the local maximum
principle directly to the unreduced derivatives of S at first contact. -/
theorem tensorMaximumPrinciple {X : Type*} {A : ℝ → X → Frame n} {T : ℝ}
    (hdata : ∀ ε > 0, ∀ t ∈ Set.Ioo 0 T, ∀ x i, FirstNull A ε t x i →
      let P := A t x
      ∃ (C : Covariant P) (N : Normal P E) (dt B b : Entries n),
        Euler P ∧ Variation P dt B b ∧
        (∀ i j, B i j = (∑ l, P.dF l * C.d₂ l l i j) + quadratic P i j) ∧
        N.HessianRule b ∧ (∀ m, P.T i i m = ε * (∑ j, P.T j j m)) ∧
        ∀ Γ, pinchingL C dt ε i + 2 * P.correction ε i Γ ≤ 0) :
    TensorMaximumPrinciple A T := by
  intro ε hε t ht x i hi
  obtain ⟨C, N, dt, B, b, he, hv, hc, hb, hg, hmax⟩ := hdata ε hε t ht x i hi
  exact N.at_contact C he hv hc hb hg hmax

end ChristoffelMinkowski.Evolution
