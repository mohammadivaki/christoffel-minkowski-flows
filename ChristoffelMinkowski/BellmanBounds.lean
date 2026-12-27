module

public import ChristoffelMinkowski.BellmanDerivative

/-!
# Uniform bounds on the differential throughout the pinched cone

All estimates hold before the positive lower bound for the speed
in Lemma 6.4. The constants for the differential use pinching and
homogeneity of degree zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

variable {n k : ℕ} {R U : Square n} {A B : Mat n} {x y : Fin n → ℝ}

open Matrix

variable {ε l L : ℝ}

theorem orthogonal_sq (hR : R * Rᵀ = 1) (q : Fin n → ℝ) :
    (∑ i, (R *ᵥ q) i ^ 2) = ∑ i, q i ^ 2 := by
  simp only [sq]
  change (R *ᵥ q) ⬝ᵥ (R *ᵥ q) = q ⬝ᵥ q
  rw [← Matrix.vecMul_transpose,← Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,Matrix.mulVec_mulVec,
    mul_eq_one_comm.mp hR, Matrix.one_mulVec]

theorem orthogonal_bound (hR : R * Rᵀ = 1) (i j : Fin n) : |R i j| ≤ 1 := by
  have he : (∑ l, (R i l)^2) = 1 := by
    simpa only [sq,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,ite_true] using
      congrArg (fun U : Square n => U i i) hR
  have hb : (R i j)^2 ≤ 1 := (Finset.single_le_sum (f := fun l => (R i l)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq he
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem finite_sum {g : Fin n → ℝ} (h : ∀ i, |g i| ≤ L) :
    |∑ i, g i| ≤ n * L := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem congruence_bound (hR : ∀ i j, |R i j| ≤ 1) (B : Mat n) (i j : Fin n) :
    |congruence R B i j| ≤ n * (n * ‖B‖) := by
  rw [congruence_apply]
  refine finite_sum fun b => ?_
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hR j b)).trans (finite_sum fun a => ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hR i a)).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (B a) b).trans (norm_le_pi_norm B a)

/-- Uniform bounds for the partial derivatives on the pinched cone. -/
structure Bounds (n k : ℕ) (ε l L : ℝ) : Prop where
  lower : 0 < l
  upper : 0 < L
  entry : ∀ x : Fin n → ℝ, Pinched ε x → ∀ i,
    fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) ∈ Icc l L

theorem exists_bounds (hk : 0 < k) (hkn : k ≤ n) (hε : 0 < ε) :
    ∃ l L, Bounds n k ε l L := by
  obtain ⟨l,L,hl,hL,h⟩ := pinched_ellipticity hk hkn hε
  exact ⟨l,L,hl,hL,fun x hx => h _ hx.1 hx.2⟩

theorem derivative_sum (k : ℕ) (x v : Fin n → ℝ) :
    fderiv ℝ (curvatureSpeed k) x v =
      ∑ i, fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) * v i := by
  have he : (∑ i, v i • (Pi.single i 1 : Fin n → ℝ)) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => arg 2; rw [← he]
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_smul,smul_eq_mul,mul_comm]

def normBound (n : ℕ) (L : ℝ) := (n:ℝ) * (L * (n * (n:ℝ)))

theorem Bounds.derivative (h : Bounds n k ε l L) (hA : A ∈ cone ε n) (B : Mat n) :
    |fderiv ℝ (matrixSpeed k) A B| ≤ normBound n L * ‖B‖ := by
  obtain ⟨R,x,hR,hx⟩ := hA
  have h₀ : Rᵀ * (Rᵀ)ᵀ = 1 := by rw [transpose_transpose,hR.left_orthogonal]
  rw [hR.derivative hx.1,derivative_sum,normBound,mul_assoc,mul_assoc,mul_assoc]
  refine finite_sum fun i => ?_
  rw [abs_mul]
  have hi := h.entry _ hx i
  exact mul_le_mul ((abs_of_pos (h.lower.trans_le hi.1)).trans_le hi.2)
    (congruence_bound (orthogonal_bound h₀) B i i) (abs_nonneg _) h.upper.le

theorem Bounds.elliptic (h : Bounds n k ε l L) (hA : A ∈ cone ε n) (q : Fin n → ℝ) :
    fderiv ℝ (matrixSpeed k) A (rankOne q) ∈ Icc (l * ∑ i, q i ^ 2) (L * ∑ i, q i ^ 2) := by
  obtain ⟨R,x,hR,hx⟩ := hA
  have h₀ : Rᵀ * (Rᵀ)ᵀ = 1 := by rw [transpose_transpose,hR.left_orthogonal]
  rw [hR.derivative hx.1,congruence_rankOne,derivative_sum,← orthogonal_sq h₀ q,
    Finset.mul_sum,Finset.mul_sum]
  simp only [Newton.diagonal,rankOne,← sq]
  exact ⟨Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h.entry _ hx i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (h.entry _ hx i).2 (sq_nonneg _)⟩

theorem Bounds.segment (h : Bounds n k ε l L) (hA : A ∈ cone ε n)
    (hB : B ∈ cone ε n) (q : Fin n → ℝ) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    fderiv ℝ (matrixSpeed k) (Regularity.segment A B s) (rankOne q) ∈
      Icc (l * ∑ i, q i ^ 2) (L * ∑ i, q i ^ 2) :=
  h.elliptic (segment_mem hA hB hs) q

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
