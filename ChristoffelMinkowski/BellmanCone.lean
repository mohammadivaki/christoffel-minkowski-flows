module

public import ChristoffelMinkowski.BellmanCongruence

/-!
# The pinched cone and the supporting inequality

In a second orthonormal frame, the diagonal of the shape operator is
a doubly stochastic average of the principal curvatures. In particular
the pinching inequalities hold on every diagonal. We apply Birkhoff's
theorem and the supporting inequality for the symmetric speed.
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

/-- The diagonal of A in the standard frame, expressed using its eigenvalues. -/
theorem Principal.stochastic (h : Principal A R x) :
    ∃ T ∈ doublyStochastic ℝ (Fin n), Newton.diagonal A = T *ᵥ x := by
  let T : Square n := Matrix.of fun i j => R i j ^ 2
  have hh : T ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _,fun i => ?_,fun j => ?_⟩
    · simpa only [T,Matrix.of_apply,sq,Matrix.mul_apply,Matrix.transpose_apply,
        Matrix.one_apply,ite_true] using congrArg (fun U : Square n => U i i) h.orthogonal
    · simpa only [T,Matrix.of_apply,sq,Matrix.mul_apply,Matrix.transpose_apply,
        Matrix.one_apply,ite_true] using congrArg (fun U : Square n => U j j) h.left_orthogonal
  refine ⟨T,hh,?_⟩
  funext i
  rw [h.spectral,Newton.diagonal,congruence_diag,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun j _ => by simp only [T,Matrix.of_apply]; ring

/-- Pinching in a principal frame. -/
def Pinched (ε : ℝ) (x : Fin n → ℝ) :=
  (∀ i, 0 < x i) ∧ (∀ i, ε * (∑ j, x j) ≤ x i)

theorem Pinched.average (hp : Pinched ε x) (hR : R ∈ doublyStochastic ℝ (Fin n)) :
    Pinched ε (R *ᵥ x) := by
  have h (i : Fin n) (c : ℝ) (hc : ∀ j, c ≤ x j) : c ≤ (R *ᵥ x) i := by
    calc
      _ = ∑ j, R i j * c := by rw [← Finset.sum_mul,sum_row_of_mem_doublyStochastic hR,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j)
        (nonneg_of_mem_doublyStochastic hR)
  constructor
  · intro i
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ x ⟨i,Finset.mem_univ _⟩
    exact (hp.1 j).trans_le (h i _ fun l => hj l (Finset.mem_univ _))
  · intro i
    rw [sum_mulVec_of_mem_doublyStochastic hR]
    exact h i _ hp.2

theorem convex_pinched (ε : ℝ) : Convex ℝ {x : Fin n → ℝ | Pinched ε x} := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i
    change 0 < a * x i + b * y i
    rcases ha.eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx.1 i).le)
        (mul_pos (by linarith) (hy.1 i))
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx.1 i)) (mul_nonneg hb (hy.1 i).le)
  · intro i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hx.2 i) ha, mul_le_mul_of_nonneg_left (hy.2 i) hb]

def cone (ε : ℝ) (n : ℕ) : Set (Mat n) :=
  {A | ∃ R x, Principal A R x ∧ Pinched ε x}

theorem diagonal_pinching (h : A ∈ cone ε n) (hU : U * Uᵀ = 1) :
    Pinched ε (Newton.diagonal (congruence U A)) := by
  obtain ⟨R,x,hR,hx⟩ := h
  obtain ⟨T,hT,he⟩ := (hR.rotate hU).stochastic
  rw [he]
  exact hx.average hT

theorem Principal.pinched (h : Principal A R x) (hA : A ∈ cone ε n) : Pinched ε x := by
  have h' := diagonal_pinching (U := Rᵀ) hA (by rw [transpose_transpose,h.left_orthogonal])
  have hd : Newton.diagonal (Newton.diag x) = x := by funext i; simp [Newton.diagonal,Newton.diag]
  rwa [h.coordinates,hd] at h'

theorem symm_of_mem (h : A ∈ cone ε n) : (Matrix.of A).IsSymm := by
  obtain ⟨_,_,h,_⟩ := h
  exact h.symmetric

theorem convex_cone (ε : ℝ) (n : ℕ) : Convex ℝ (cone ε n) := by
  intro A hA B hB a b ha hb hab
  have hs : (Matrix.of (a • A + b • B)).IsSymm := by
    change (a • Matrix.of A + b • Matrix.of B).IsSymm
    rw [IsSymm,transpose_add,transpose_smul,transpose_smul,(symm_of_mem hA).eq,
      (symm_of_mem hB).eq]
  obtain ⟨R,x,h⟩ := diagonalize hs
  have hr : Rᵀ * (Rᵀ)ᵀ = 1 := by rw [transpose_transpose,h.left_orthogonal]
  have hw := convex_pinched ε (diagonal_pinching hA hr) (diagonal_pinching hB hr) ha hb hab
  refine ⟨R,x,h,?_⟩
  have he : x = a • Newton.diagonal (congruence Rᵀ A) + b • Newton.diagonal (congruence Rᵀ B) := by
    have hc := h.coordinates
    rw [map_add,map_smul,map_smul] at hc
    funext j
    simpa [Newton.diag,Newton.diagonal] using congrArg (fun M => M j j) hc.symm
  rw [he]
  exact hw

theorem segment_mem (hA : A ∈ cone ε n) (hB : B ∈ cone ε n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Regularity.segment A B s ∈ cone ε n := by
  rw [Regularity.segment,smul_sub,← add_sub_assoc,← sub_add_eq_add_sub,show A - s • A = (1-s) • A by
    rw [sub_smul,one_smul]]
  exact convex_cone ε n hA hB (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

theorem supporting_diagonal (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) (hR : R ∈ doublyStochastic ℝ (Fin n)) :
    curvatureSpeed k y ≤ fderiv ℝ (curvatureSpeed k) x (R *ᵥ y) := by
  obtain ⟨w,hw,hsum,h⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hR
  rw [← h,Matrix.sum_mulVec,map_sum]
  calc
    _ = ∑ σ, w σ * curvatureSpeed k y := by rw [← Finset.sum_mul,hsum,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [smul_mulVec,map_smul,smul_eq_mul,permMatrix_mulVec]
      have hp : curvatureSpeed k (y ∘ σ) = curvatureSpeed k y := by
        have hh (j) : pk j (y ∘ σ) = pk j y := pk_perm _ _ _
        rw [curvatureSpeed,hh,hh,curvatureSpeed]
      exact mul_le_mul_of_nonneg_left (hp.symm.trans_le
        (curvature_tangent (y := y ∘ σ) hk hkn hx (fun i => hy (σ i)))) (hw σ)

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
