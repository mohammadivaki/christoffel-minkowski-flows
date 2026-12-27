module

public import ChristoffelMinkowski.MatrixSpeed
public import ChristoffelMinkowski.RoundEllipticity
import Mathlib.Analysis.Matrix.Spectrum
public import ChristoffelMinkowski.BellmanChart

/-!
# Congruences and principal coordinates in (6.4)

When the metric of the radial graph varies we represent the shape
operator in an orthonormal frame. The Hessian then enters through a
congruence, which preserves nonnegative rank-one matrices.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

variable {n k : ℕ} {R U : Square n} {A B : Mat n} {x y : Fin n → ℝ}

def entries (R : Square n) : Mat n := fun i j => R i j

@[simp] theorem of_entries (R : Square n) : Matrix.of (entries R) = R := rfl
@[simp] theorem entries_of (A : Mat n) : entries (Matrix.of A) = A := rfl

theorem of_diag (x : Fin n → ℝ) : Matrix.of (Newton.diag x) = Matrix.diagonal x := by
  ext i j
  simp [Newton.diag, Matrix.diagonal_apply]

def congruence (R : Square n) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => entries (R * Matrix.of M * Rᵀ)
    map_add' := by
      intro A B
      change entries (R * (Matrix.of A + Matrix.of B) * Rᵀ) = _
      rw [mul_add,add_mul]
      rfl
    map_smul' := by
      intro c A
      change entries (R * (c • Matrix.of A) * Rᵀ) = _
      rw [Matrix.mul_smul,Matrix.smul_mul]
      rfl }

theorem congruence_eq (R : Square n) (A : Mat n) :
    Matrix.of (congruence R A) = R * Matrix.of A * Rᵀ := rfl

theorem congruence_apply (R : Square n) (A : Mat n) (i j : Fin n) :
    congruence R A i j = ∑ b, (∑ a, R i a * A a b) * R j b := by
  change (R * Matrix.of A * Rᵀ) i j = _
  simp only [Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]

@[simp] theorem congruence_one (A : Mat n) : congruence 1 A = A := by
  apply Matrix.of.injective
  simp [congruence_eq]

theorem congruence_mul (R U : Square n) (A : Mat n) :
    congruence R (congruence U A) = congruence (R * U) A := by
  apply Matrix.of.injective
  simp only [congruence_eq,Matrix.transpose_mul,mul_assoc]

theorem congruence_symm (R : Square n) (hA : (Matrix.of A).IsSymm) :
    (Matrix.of (congruence R A)).IsSymm := by
  rw [congruence_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul,hA.eq,mul_assoc]

theorem congruence_diag (R : Square n) (x : Fin n → ℝ) (i j : Fin n) :
    congruence R (Newton.diag x) i j = ∑ l, R i l * x l * R j l := by
  change (R * Matrix.of (Newton.diag x) * Rᵀ) i j = _
  rw [of_diag, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

theorem congruence_rankOne (R : Square n) (q : Fin n → ℝ) :
    congruence R (rankOne q) = rankOne (R *ᵥ q) := by
  funext i j
  rw [congruence_apply,rankOne,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  simp only [rankOne,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- R has as columns an orthonormal basis of eigenvectors of A. -/
structure Principal (A : Mat n) (R : Square n) (x : Fin n → ℝ) : Prop where
  orthogonal : R * Rᵀ = 1
  spectral : A = congruence R (Newton.diag x)

theorem diagonalize {A : Mat n} (h : (Matrix.of A).IsSymm) :
    ∃ (R : Square n) (x : Fin n → ℝ), Principal A R x := by
  have ha := Matrix.isHermitian_iff_isSymm.mpr h
  let R := ha.eigenvectorUnitary
  refine ⟨R.val,ha.eigenvalues,?_,?_⟩
  · have hh := R.property.2
    rwa [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  · apply Matrix.of.injective
    rw [congruence_eq,of_diag]
    have hh := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hh
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using! hh

theorem diag_principal (x : Fin n → ℝ) : Principal (Newton.diag x) 1 x :=
  ⟨by simp,by simp⟩

namespace Principal

variable (h : Principal A R x)

include h

theorem left_orthogonal : Rᵀ * R = 1 := mul_eq_one_comm.mp h.orthogonal

theorem symmetric : (Matrix.of A).IsSymm := by
  rw [h.spectral]
  apply congruence_symm
  rw [of_diag]
  exact Matrix.isSymm_diagonal _

theorem rotate (hu : U * Uᵀ = 1) : Principal (congruence U A) (U * R) x := by
  refine ⟨?_,?_⟩
  · rw [Matrix.transpose_mul,← mul_assoc, mul_assoc U R, h.orthogonal, mul_one, hu]
  · rw [h.spectral,congruence_mul]

theorem matrix : PrincipalMatrix x A := by
  refine ⟨R,Rᵀ,h.orthogonal,?_⟩
  rw [h.spectral,congruence_eq,of_diag,mul_assoc _ Rᵀ,h.left_orthogonal,mul_one]

theorem coordinates : congruence Rᵀ A = Newton.diag x := by
  rw [h.spectral,congruence_mul,h.left_orthogonal,congruence_one]

theorem trace : (∑ i, A i i) = ∑ i, x i := by
  change (Matrix.of A).trace = _
  rw [h.spectral,congruence_eq,of_diag,Matrix.trace_mul_cycle,h.left_orthogonal,one_mul,
    Matrix.trace_diagonal]

end Principal

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
