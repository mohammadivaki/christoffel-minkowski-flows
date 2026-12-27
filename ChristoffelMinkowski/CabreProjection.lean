module

public import ChristoffelMinkowski.CabreGeometry

/-!
# Ellipticity after adding the radial second derivative

The normal of the radial graph makes an angle strictly less than π/2
with the ray. Its tangent space and the ray span the ambient space
with uniform bounds.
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


variable {R : Square n} {d c : ℝ} {w : Fin n → ℝ}

def rotate (b : Fin n → Ambient n) (R : Square n) (i : Fin n) :=
  basis b (Rᵀ i)

theorem rotated_sum (hR : Rᵀ * R = 1) (hb : Newton.Frame N b) (v : Ambient n) :
    (∑ i, ⟪v,rotate b R i⟫ ^ 2) = ‖v‖ ^ 2 - ⟪N,v⟫ ^ 2 := by
  have he (i) : ⟪v,rotate b R i⟫ = (Rᵀ *ᵥ fun j => ⟪b j,v⟫) i := by
    simp only [rotate,basis_apply,inner_sum,real_inner_smul_right,real_inner_comm v (b _),
      Matrix.mulVec,dotProduct]
  simp only [he]
  rw [orthogonal_sq (R := Rᵀ) (by rwa [Matrix.transpose_transpose]),norm_projection hb]

theorem projected (hN : ‖N‖ = 1) (hX : ‖X‖ = 1) (hc : 0 < c) (h : c ≤ ⟪X,N⟫)
    (v : Ambient n) :
    c^2/3 * ‖v‖^2 ≤ ⟪v,X⟫^2 + (‖v‖^2 - ⟪N,v⟫^2) := by
  let z := v - ⟪N,v⟫ • N
  have hp := abs_real_inner_le_norm z X
  have hz : ‖z‖^2 = ‖v‖^2 - ⟪N,v⟫^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [z,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm v N]
    rw [norm_smul,hN,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  rw [hX,mul_one] at hp
  have hh := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs,hz] at hh
  have he : ⟪z,X⟫ = ⟪v,X⟫ - ⟪N,v⟫ * ⟪X,N⟫ := by
    unfold z
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm N X]
  rw [he] at hh
  have hc' : c ≤ 1 := h.trans ((real_inner_le_norm _ _).trans_eq (by rw [hX,hN,mul_one]))
  have h₀ : 0 ≤ ‖v‖^2 - ⟪N,v⟫^2 := hz ▸ sq_nonneg _
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ hc.le hc' (n := 2)) h₀
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le h 2) (sq_nonneg ⟪N,v⟫)
  linarith only [h₁,h₂,hh,sq_nonneg (2*⟪v,X⟫ - ⟪N,v⟫*⟪X,N⟫),sq_nonneg ⟪v,X⟫]

def lam (P : Continuation.Bounds) (l : ℝ) :=
  min 1 (cosine P / 4 / P.D^2 * l) * (cosine P ^ 2 / 3)

def Lam (P : Continuation.Bounds) (L : ℝ) := 1 + 4 / (2 * P.δ)^2 * L

theorem lam_pos (P : Continuation.Bounds) (hl : 0 < l) : 0 < lam P l := by
  have hd := P.diameter_pos
  have hc := cosine_pos P
  unfold lam
  positivity

theorem factor_bounds (hc : c ∈ Icc (cosine P) 1) (hd : d ∈ Icc (1/2:ℝ) 2)
    {r : ℝ} (hr : r ∈ Icc (2 * P.δ) P.D) :
    c * d^2 / r^2 ∈ Icc (cosine P / 4 / P.D^2) (4 / (2 * P.δ)^2) := by
  have h₀ := cosine_pos P
  have h₁ := h₀.trans_le hc.1
  have h₂ := mul_pos zero_lt_two P.radius_pos
  have h₃ := h₂.trans_le hr.1
  have h₄ : 0 < d := by linarith [hd.1]
  constructor
  · have hh : cosine P / 4 ≤ c * d^2 := by
      have := mul_le_mul hc.1 (pow_le_pow_left₀ (by norm_num) hd.1 2)
        (sq_nonneg _) h₁.le
      linarith
    exact div_le_div₀ (by positivity) hh (sq_pos_of_pos h₃) (pow_le_pow_left₀ h₃.le hr.2 2)
  · have hh : c*d^2 ≤ 4 := by
      nlinarith [mul_le_of_le_one_left (sq_nonneg d) hc.2,hd.2]
    exact div_le_div₀ (by norm_num) hh (sq_pos_of_pos h₂) (pow_le_pow_left₀ h₂.le hr.1 2)

theorem lift_coefficients (hl : 0 < l) (hL : 0 < L)
    (hX : ‖X‖ = 1) (hc : cosine P ≤ ⟪X,N⟫)
    (hb : Newton.Frame N b) (hR : Rᵀ * R = 1)
    (hw : ∀ i, w i ∈ Icc l L)
    (hd : d ∈ Icc (cosine P / 4 / P.D^2) (4 / (2 * P.δ)^2)) :
    Coefficients (lam P l) (max (lam P l) (Lam P L)) 0
      (lift X (rotate b R) (fun i => d * w i)) 0 := by
  have h₀ := cosine_pos P
  have h₁ := P.diameter_pos
  have h₂ := P.radius_pos
  let a := min 1 (cosine P / 4 / P.D^2 * l)
  have ha : 0 < a := by unfold a; positivity
  have hd' := (show 0 < cosine P / 4 / P.D^2 by positivity).trans_le hd.1
  refine ⟨lift_symm _ _ _,fun v => ?_,by simp⟩
  rw [lift_quad]
  have hs := rotated_sum hR hb v
  constructor
  · rw [lam,mul_assoc]
    have hp := projected hb.unit hX h₀ hc v
    rw [← hs] at hp
    apply (mul_le_mul_of_nonneg_left hp ha.le).trans
    rw [mul_add,Finset.mul_sum]
    refine add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)) ?_
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (mul_le_mul hd.1 (hw i).1 hl.le hd'.le)) (sq_nonneg _)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    rw [Lam,add_mul,one_mul]
    have hv := abs_real_inner_le_norm v X
    rw [hX,mul_one] at hv
    refine add_le_add (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2) ?_
    have ht : ∑ i, ⟪v,rotate b R i⟫ ^ 2 ≤ ‖v‖^2 :=
      hs.trans_le (sub_le_self _ (sq_nonneg _))
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (mul_le_mul hd.2 (hw i).2 (hl.le.trans (hw i).1) (by positivity)) (sq_nonneg _)

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
