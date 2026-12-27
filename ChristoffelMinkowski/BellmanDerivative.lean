module

public import ChristoffelMinkowski.BellmanCone

/-!
# Matrix derivative in an arbitrary frame

Newton's recursion commutes with orthogonal changes of basis. This
identifies the differential of the quotient at every positive matrix,
including matrices with repeated eigenvalues. We then transfer the
supporting inequality and ellipticity from the principal frame.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

variable {n k : ℕ} {R U : Square n} {A B : Mat n} {x y : Fin n → ℝ}

open Matrix

variable {ε : ℝ}

theorem trace_rotation (hR : R * Rᵀ = 1) (A : Mat n) :
    (Matrix.of (congruence R A)).trace = (Matrix.of A).trace := by
  rw [congruence_eq,Matrix.trace_mul_cycle,mul_eq_one_comm.mp hR,one_mul]

theorem step_rotation (hR : R * Rᵀ = 1) (A B : Mat n) :
    Newton.step (congruence R A) (congruence R B) = congruence R (Newton.step A B) := by
  have he (A B : Mat n) : Matrix.of (Newton.step A B) = Matrix.of A * Matrix.of B := rfl
  apply Matrix.of.injective
  rw [he,congruence_eq,congruence_eq,congruence_eq,he]
  simp only [mul_assoc, ← mul_assoc Rᵀ R, mul_eq_one_comm.mp hR, one_mul]

theorem scalar_rotation (hR : R * Rᵀ = 1) (A B : Mat n) (k : ℕ) :
    Newton.scalar k (congruence R A) (congruence R B) = Newton.scalar k A B := by
  rw [Newton.scalar,step_rotation hR]
  exact congrArg (· / ((k:ℝ) + 1)) (trace_rotation hR _)

theorem tensor_rotation (hR : R * Rᵀ = 1) (A : Mat n) (k : ℕ) :
    Newton.tensor k (congruence R A) = congruence R (Newton.tensor k A) := by
  have he : congruence R (Newton.diag (fun _ => 1)) = Newton.diag (fun _ => 1) := by
    apply Matrix.of.injective
    rw [congruence_eq,of_diag,Matrix.diagonal_one,mul_one,hR]
  induction k with
  | zero =>
    simp only [Newton.tensor]
    exact he.symm
  | succ k ih =>
    have hh (A : Mat n) : Newton.tensor (k+1) A =
        Newton.scalar k (Newton.tensor k A) A • Newton.diag (fun _ => 1) -
          Newton.step (Newton.tensor k A) A := by
      funext i j
      simp [Newton.tensor,Newton.diag,mul_ite]
    rw [hh,hh,ih,scalar_rotation hR,step_rotation hR,map_sub,map_smul,he]

theorem matrixPk_rotation (hR : R * Rᵀ = 1) (A : Mat n) (k : ℕ) :
    matrixPk k (congruence R A) = matrixPk k A := by
  cases k with
  | zero => rfl
  | succ k => rw [matrixPk,tensor_rotation hR,scalar_rotation hR,matrixPk]

theorem rotation (hR : R * Rᵀ = 1) (A : Mat n) (k : ℕ) :
    matrixSpeed k (congruence R A) = matrixSpeed k A := by
  rw [matrixSpeed,matrixPk_rotation hR,matrixPk_rotation hR,matrixSpeed]

theorem Principal.smooth (h : Principal A R x) (hx : ∀ i, 0 < x i) (k : ℕ) :
    ContDiffAt ℝ ∞ (matrixSpeed k) A := by
  have he : matrixSpeed k (n := n) = matrixSpeed k ∘ congruence Rᵀ :=
    funext fun _ => (rotation (R := Rᵀ) (by rw [transpose_transpose,h.left_orthogonal]) _ k).symm
  rw [he]
  apply ContDiffAt.comp _ _ (congruence Rᵀ).contDiff.contDiffAt
  rw [h.coordinates]
  exact matrixSpeed_smooth k hx

theorem speed_smooth (h : A ∈ cone ε n) (k : ℕ) : ContDiffAt ℝ ∞ (matrixSpeed k) A := by
  obtain ⟨_,_,h,hx⟩ := h
  exact h.smooth hx.1 k

theorem Principal.derivative (h : Principal A R x) (hx : ∀ i, 0 < x i) (k : ℕ) (B : Mat n) :
    fderiv ℝ (matrixSpeed k) A B =
      fderiv ℝ (curvatureSpeed k) x (Newton.diagonal (congruence Rᵀ B)) := by
  have h₀ : DifferentiableAt ℝ (matrixSpeed k) (congruence Rᵀ A) := by
    rw [h.coordinates]
    exact (matrixSpeed_smooth k hx).differentiableAt (by simp)
  have he : (matrixSpeed k ∘ congruence Rᵀ) = matrixSpeed k :=
    funext fun _ => rotation (R := Rᵀ) (by rw [transpose_transpose,h.left_orthogonal]) _ k
  have hh := DFunLike.congr_fun (h₀.hasFDerivAt.comp A
    (congruence Rᵀ).hasFDerivAt).fderiv B
  rw [he,h.coordinates,ContinuousLinearMap.comp_apply,matrixSpeed_derivative k hx] at hh
  exact hh

theorem supporting (hk : 0 < k) (hkn : k ≤ n) (hA : A ∈ cone ε n) (hB : B ∈ cone ε n) :
    matrixSpeed k B ≤ fderiv ℝ (matrixSpeed k) A B := by
  obtain ⟨R,x,hR,hx⟩ := hA
  obtain ⟨U,y,hU,hy⟩ := hB
  have hr : Rᵀ * (Rᵀ)ᵀ = 1 := by rw [transpose_transpose,hR.left_orthogonal]
  obtain ⟨T,hT,ht⟩ := (hU.rotate hr).stochastic
  rw [hR.derivative hx.1,ht,hU.matrix.speed_eq]
  exact supporting_diagonal hk hkn hx.1 hy.1 hT

theorem euler (hk : 0 < k) (hkn : k ≤ n) (hA : A ∈ cone ε n) :
    fderiv ℝ (matrixSpeed k) A A = matrixSpeed k A := by
  obtain ⟨R,x,hR,hx⟩ := hA
  rw [hR.derivative hx.1,hR.coordinates,hR.matrix.speed_eq]
  have hh : Newton.diagonal (Newton.diag x) = x := by funext i; simp [Newton.diagonal,Newton.diag]
  rw [hh,curvatureSpeed_euler hk hkn hx.1]

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
