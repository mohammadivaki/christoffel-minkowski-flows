module

public import ChristoffelMinkowski.Radii
public import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant

/-!
# The binomial coefficient in the mixed discriminant

The mixed discriminant of a diagonal map repeated $k$ times and the identity
repeated $n-k$ times is the normalized $k$-th elementary symmetric polynomial.
We sum over all choices of the $k$ positions occupied by the diagonal map.
By symmetry each choice contributes the same mixed discriminant. For each
permutation in the diagonal formula, the sum over positions is $p_k$.
-/

@[expose] public section
noncomputable section

namespace ChristoffelMinkowski.Introduction

open Finset

variable {n k : ℕ}

namespace Area

private theorem matching_slots {s t : Finset (Fin n)} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ t ↔ i ∈ s := by
  let e : {i // i ∈ s} ≃ {i // i ∈ t} := equivOfCardEq h
  let f : {i // i ∉ s} ≃ {i // i ∉ t} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_congr e])
  refine ⟨Equiv.subtypeCongr e f, fun i => ?_⟩
  by_cases hi : i ∈ s
  · rw [iff_true_intro hi]
    simp [Equiv.subtypeCongr, hi]
  · rw [iff_false_intro hi]
    simpa [Equiv.subtypeCongr, hi] using (f ⟨i, hi⟩).prop

private def slots (r : Fin n → ℝ) (s : Finset (Fin n)) (i : Fin n) :=
  if i ∈ s then Matrix.diagonal r else 1

private theorem slots_card (r : Fin n → ℝ) {s t : Finset (Fin n)} (h : s.card = t.card) :
    Matrix.mixedDiscriminant (slots r s) = Matrix.mixedDiscriminant (slots r t) := by
  obtain ⟨σ, hσ⟩ := matching_slots h
  rw [← Matrix.mixedDiscriminant_comp_perm (slots r t) σ]
  congr 1
  funext i
  simp [slots, hσ]

private theorem slots_eq (r : Fin n → ℝ) (s : Finset (Fin n)) :
    Matrix.mixedDiscriminant (slots r s) =
      1 / (n.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin n), ∏ j ∈ s, r (τ.symm j) := by
  let d := fun i j => if i ∈ s then r j else 1
  have he : slots r s = fun i => Matrix.diagonal (d i) := by
    funext i
    by_cases h : i ∈ s <;> simp [slots, d, h]
  rw [he, Matrix.mixedDiscriminant_diagonal]
  refine congrArg (_ * ·) (sum_congr rfl fun τ _ => ?_)
  have hf : {j ∈ (univ : Finset (Fin n)) | j ∈ s} = s := by ext; simp
  simpa only [d, Equiv.symm_apply_apply, ← prod_filter, hf] using
    Equiv.prod_comp τ (fun j => if j ∈ s then r (τ.symm j) else 1)

private theorem sum_slots (k : ℕ) (r : Fin n → ℝ) :
    ∑ s ∈ univ.powersetCard k, Matrix.mixedDiscriminant (slots r s) = pk k r := by
  simp_rw [slots_eq]
  rw [← mul_sum, sum_comm]
  change 1 / (n.factorial : ℝ) * ∑ τ : Equiv.Perm (Fin n),
    pk k (fun j => r (τ.symm j)) = _
  simp_rw [pk_perm]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_pos.ne'), one_mul]

theorem diagonal_mixed (hkn : k ≤ n) (r : Fin n → ℝ) :
    Matrix.mixedDiscriminant (fun i => if i.val < k then Matrix.diagonal r else 1) =
      pk k r / (n.choose k : ℝ) := by
  let t := univ.map (Fin.castLEEmb hkn)
  have ht : t.card = k := by simp [t]
  have hi (i : Fin n) : i ∈ t ↔ i.val < k := by
    simp only [t, mem_map, mem_univ, true_and]
    exact ⟨by rintro ⟨j, rfl⟩; exact j.isLt, fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩⟩
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  refine (eq_div_iff hc.ne').mpr ?_
  rw [mul_comm, ← sum_slots]
  calc
    _ = ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k,
        Matrix.mixedDiscriminant (slots r t) := by
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 2
      funext i
      simp [slots, hi]
    _ = _ := sum_congr rfl fun _ hs => slots_card r (ht.trans (mem_powersetCard.mp hs).2.symm)

/-- In an eigenbasis of the tangential Hessian, the $k$-th mixed discriminant
is the mean of the products of $k$ distinct principal radii. -/
theorem mixed {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hd : Module.finrank ℝ W = n) (hkn : k ≤ n) (b : Module.Basis (Fin n) ℝ W)
    (A : W →ₗ[ℝ] W) (r : Fin n → ℝ) (hA : ∀ i, A (b i) = r i • b i) :
    LinearMap.mixedDiscriminant (fun j => if j.val < k then A else LinearMap.id) =
      pk k r / (n.choose k : ℝ) := by
  subst n
  have he : LinearMap.toMatrix b b A = Matrix.diagonal r := by
    ext i j
    by_cases hij : i = j <;> simp [LinearMap.toMatrix_apply, hA, hij]
  rw [LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant b, ← diagonal_mixed hkn]
  congr 1
  funext i
  by_cases hi : i.val < k <;> simp [hi, he]

end Area
end ChristoffelMinkowski.Introduction
