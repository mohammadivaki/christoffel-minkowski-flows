module

public import ChristoffelMinkowski.AndrewsInequality
public import ChristoffelMinkowski.NewtonRecursion
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# The quotient speed of a mixed Weingarten matrix

We evaluate the elementary symmetric polynomials by the Newton recursion.
This gives a smooth function of the matrix near every positive diagonal
matrix. Its value in a moving basis follows by similarity. Both derivatives
in a principal frame are the Fréchet derivatives of this function.
-/

@[expose] public section
noncomputable section

open Finset hiding diag
open Filter Topology
open scoped ContDiff
namespace ChristoffelMinkowski.Pinching
open Evolution Spherical.Newton

variable {n k : ℕ} {x : Fin n → ℝ} {M : Entries n}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The columns of the inverse change of coordinates give principal directions. -/
def PrincipalMatrix (x : Fin n → ℝ) (M : Entries n) : Prop :=
  ∃ R U : Square n, R * U = 1 ∧ Matrix.of M * R = R * Matrix.diagonal x

theorem Spectral.principal {A : Frame n} (hs : Spectral A M) : PrincipalMatrix A.κ M := by
  obtain ⟨B,hc,_,hb⟩ := hs
  let R : Square n := Matrix.of fun i j => B j i
  let U : Square n := Matrix.of B
  have hu : R * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hc i j
  have hm : Matrix.of M = R * Matrix.diagonal A.κ * U := by
    ext i j
    rw [Matrix.mul_apply, Matrix.of_apply, hb]
    exact sum_congr rfl fun p _ => by
      rw [Matrix.mul_diagonal, mul_comm (R i p)]; rfl
  refine ⟨R, U, hu, ?_⟩
  rw [hm, mul_assoc, mul_eq_one_comm.mp hu, mul_one]

def matrixPk : ℕ → Entries n → ℝ
  | 0, _ => 1
  | k+1, M => scalar k (tensor k M) M

namespace PrincipalMatrix

variable {R U : Square n} (hu : R * U = 1) (hm : Matrix.of M * R = R * Matrix.diagonal x)

include hu in
private theorem trace {A D : Square n} (he : A * R = R * D) : A.trace = D.trace := by
  calc
    _ = (A * R * U).trace := by rw [mul_assoc, hu, mul_one]
    _ = D.trace := by rw [he, Matrix.trace_mul_cycle, mul_eq_one_comm.mp hu, one_mul]

include hu hm in
private theorem scalar_eq {T B : Entries n} (hT : Matrix.of T * R = R * Matrix.of B) :
    scalar k T M = scalar k B (diag x) := by
  have ha : Matrix.of T * Matrix.of M * R = R * (Matrix.of B * Matrix.diagonal x) := by
    rw [mul_assoc, hm, ← mul_assoc, hT, mul_assoc]
  exact congrArg (· / ((k : ℝ) + 1)) (trace hu ha)

include hu hm in
private theorem tensor_eq (k : ℕ) :
    Matrix.of (tensor k M) * R = R * Matrix.of (tensor k (diag x)) := by
  induction k with
  | zero =>
    have he (A : Entries n) : Matrix.of (tensor 0 A) = (1 : Square n) := by
      ext i j
      simp [tensor, diag, Matrix.one_apply]
    rw [he, he, one_mul, mul_one]
  | succ k ih =>
    have he (A : Entries n) : Matrix.of (tensor (k + 1) A) =
        scalar k (tensor k A) A • (1 : Square n) - Matrix.of (tensor k A) * Matrix.of A := by
      ext i j
      simp [tensor, step, Matrix.one_apply, Matrix.mul_apply, mul_ite]
    rw [he, he, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      scalar_eq hu hm ih, mul_assoc, hm, ← mul_assoc, ih, mul_assoc]
    rfl

theorem matrixPk_eq (h : PrincipalMatrix x M) (k : ℕ) : matrixPk k M = pk k x := by
  obtain ⟨R, U, hu, hm⟩ := h
  cases k with
  | zero => simp [matrixPk]
  | succ k =>
    rw [matrixPk, scalar_eq hu hm (tensor_eq hu hm k), tensor_diag, scalar_diag]

end PrincipalMatrix

def matrixSpeed (k : ℕ) (M : Entries n) :=
  (matrixPk n M / matrixPk (n-k) M) ^ ((1 : ℝ) / k)

theorem PrincipalMatrix.speed_eq (h : PrincipalMatrix x M) (k : ℕ) :
    matrixSpeed k M = curvatureSpeed k x := by
  rw [matrixSpeed, h.matrixPk_eq, h.matrixPk_eq, curvatureSpeed]

theorem matrixPk_diag (k : ℕ) (x : Fin n → ℝ) : matrixPk k (diag x) = pk k x := by
  cases k with
  | zero => simp [matrixPk]
  | succ k => rw [matrixPk, tensor_diag, scalar_diag]

private theorem tensor_smooth (k : ℕ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun M : Entries n => tensor k M i j) := by
  induction k generalizing i j with
  | zero => exact contDiff_const
  | succ k ih =>
    simp only [tensor, scalar, step]
    by_cases h : i = j
    · simp only [ite_eq_left h]
      fun_prop
    simp only [ite_eq_right h]
    fun_prop

theorem matrixPk_smooth (k : ℕ) : ContDiff ℝ ∞ (matrixPk k : Entries n → ℝ) := by
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    have hh := tensor_smooth (n := n) k
    unfold matrixPk scalar step
    fun_prop

theorem matrixSpeed_smooth (k : ℕ) (hp : ∀ i, 0 < x i) :
    ContDiffAt ℝ ∞ (matrixSpeed k) (diag x) := by
  have hn : 0 < matrixPk n (diag x) := by rw [matrixPk_diag]; exact pk_pos le_rfl hp
  have hk : 0 < matrixPk (n-k) (diag x) := by
    rw [matrixPk_diag]; exact pk_pos (Nat.sub_le n k) hp
  exact ((matrixPk_smooth n).contDiffAt.div (matrixPk_smooth (n-k)).contDiffAt hk.ne'
    ).rpow_const_of_ne (div_pos hn hk).ne'

theorem pk_prime (x : Fin n → ℝ) (M : Entries n) (k : ℕ) :
    HasDerivAt (fun t : ℝ => matrixPk k (diag x + t • M))
      (fderiv ℝ (pk k) x (diagonal M)) 0 := by
  cases k with
  | zero =>
    have he : pk 0 (n := n) = fun _ => 1 := funext pk_zero
    rw [he, fderiv_const_apply]
    exact hasDerivAt_const _ _
  | succ k =>
    have hd (i j) : HasDerivAt (fun t : ℝ => (diag x + t • M) i j) (M i j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (M i j)).const_add (diag x i j)
    have h₀ : diag x + (0 : ℝ) • M = diag x := by simp
    exact scalar_deriv (A := fun t => diag x + t • M) h₀ hd k
      (tensor_deriv (A := fun t => diag x + t • M) h₀ hd k)

theorem matrixSpeed_derivative (k : ℕ) (hp : ∀ i, 0 < x i) (M : Entries n) :
    fderiv ℝ (matrixSpeed k) (diag x) M = fderiv ℝ (curvatureSpeed k) x (diagonal M) := by
  let v := diagonal M
  have hn := pk_pos (Nat.sub_le n k) hp
  have hp' := div_pos (pk_pos le_rfl hp) hn
  have hm (j : ℕ) : matrixPk j (diag x + (0 : ℝ) • M) = pk j x := by simp [matrixPk_diag]
  have hl := ((pk_prime x M n).div (pk_prime x M (n-k))
    (by rw [hm]; exact hn.ne')).rpow_const (p := (1 : ℝ) / k)
      (Or.inl (by rw [Pi.div_apply, hm, hm]; exact hp'.ne'))
  have hc (j : ℕ) : HasDerivAt (fun t : ℝ => pk j (x + t • v)) (fderiv ℝ (pk j) x v) 0 :=
    (differentiable_pk _ x).hasFDerivAt.hasLineDerivAt v
  have hr := ((hc n).div (hc (n-k)) (by simp [hn.ne'])).rpow_const (p := (1 : ℝ) / k)
    (Or.inl (by simpa using hp'.ne'))
  have h₁ : HasDerivAt (fun t : ℝ => matrixSpeed k (diag x + t • M))
      (fderiv ℝ (matrixSpeed k) (diag x) M) 0 :=
    ((matrixSpeed_smooth k hp).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _
  have h₂ : HasDerivAt (fun t : ℝ => curvatureSpeed k (x + t • v))
      (fderiv ℝ (curvatureSpeed k) x v) 0 :=
    (differentiableAt_curvatureSpeed k hp).hasFDerivAt.hasLineDerivAt _
  simp only [Pi.div_apply, hm] at hl
  simp only [Pi.div_apply, zero_smul, add_zero] at hr
  exact (h₁.unique hl).trans (hr.unique h₂)

def delta (p q : Fin n) : Entries n := fun i j => if p = i ∧ q = j then 1 else 0

private theorem delta_sum (M : Entries n) :
    (∑ p, ∑ q, M p q • delta p q) = M := by
  funext i j
  simp [delta, ite_and, mul_ite]

private theorem clm_sum (L : Entries n →L[ℝ] ℝ) (M : Entries n) :
    L M = ∑ p, ∑ q, L (delta p q) * M p q := by
  conv_lhs => rw [← delta_sum M]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem bilinear_sum (B : Entries n →L[ℝ] Entries n →L[ℝ] ℝ) (M Q : Entries n) :
    B M Q = ∑ p, ∑ q, ∑ r, ∑ s, B (delta r s) (delta p q) * Q p q * M r s := by
  rw [clm_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [← ContinuousLinearMap.flip_apply, clm_sum, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by rw [ContinuousLinearMap.flip_apply]; ring

/-- The frame data are determined by the curvatures, the multiplier,
the anisotropy and its spherical Hessian, and the covariant derivative of h. -/
def principalFrame (k : ℕ) (x : Fin n → ℝ) (μ f : ℝ) (q : Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) : Frame n where
  κ := x
  μ := μ
  f := f
  q := q
  T := T
  F := curvatureSpeed k x
  dF i := fderiv ℝ (curvatureSpeed k) x (Pi.single i 1)
  ddF p q r s := fderiv ℝ (fderiv ℝ (matrixSpeed k)) (diag x) (delta r s) (delta p q)

theorem matrixSpeed_spectral (k : ℕ) (P : Frame n) (M : Entries n) (h : Spectral P M) :
    matrixSpeed k M = curvatureSpeed k P.κ :=
  h.principal.speed_eq k

def matrixSpeed_derivatives (k : ℕ) (x : Fin n → ℝ) (μ f : ℝ) (q : Fin n → ℝ)
    (T : Fin n → Fin n → Fin n → ℝ) (hp : ∀ i, 0 < x i) :
    SpeedDerivatives (principalFrame k x μ f q T) (matrixSpeed k) where
  D := fderiv ℝ (matrixSpeed k) (diag x)
  D₂ := fderiv ℝ (fderiv ℝ (matrixSpeed k)) (diag x)
  first := ((matrixSpeed_smooth k hp).differentiableAt (by simp)).hasFDerivAt
  second := (((matrixSpeed_smooth k hp).fderiv_right (m := ∞) (by simp)
    ).differentiableAt (by simp)).hasFDerivAt
  diagonal := by
    intro M
    rw [matrixSpeed_derivative k hp]
    have he : diagonal M = ∑ i, M i i • (Pi.single i 1 : Fin n → ℝ) := by
      funext j
      simp [Pi.single_apply, diagonal]
    rw [he, map_sum]
    exact sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  components := bilinear_sum _

end ChristoffelMinkowski.Pinching
