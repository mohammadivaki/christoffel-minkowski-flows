module

public import ChristoffelMinkowski.CabreRange

/-!
# Centered second differences

Apply the support inequality at the middle point to both endpoints.
The factor `h⁻²` in the resulting error is multiplied by the square of
the cylinder radius in the weak Harnack inequality.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

def difference (w : E n → ℝ) (v : E n) (h : ℝ) : E n → ℝ :=
  (h ^ 2)⁻¹ • (((fun y => w (y + h • v)) + (fun y => w (y + (-h) • v))) +
    (-2 : ℝ) • w)

theorem shift_dist (x : E n) (hv : ‖v‖ = 1) (s : ℝ) : dist (x + s • v) x = |s| := by
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs]

theorem shift_mem (hy : y ∈ closedBall x (R/2)) (hv : ‖v‖ = 1)
    (hh : h ≤ R/2) (hs : s ∈ Icc (-h) h) : y + s • v ∈ closedBall x R := by
  rw [mem_closedBall]
  have h₀ := dist_triangle (y + s • v) y x
  rw [shift_dist y hv] at h₀
  linarith [mem_closedBall.mp hy,abs_le.mpr hs]

theorem Supported.intermediate (hw : Supported (closedBall x R) l L K β w)
    (hy : y ∈ closedBall x (R/2)) (hv : ‖v‖ = 1) (hh : 0 < h) (hhR : h ≤ R/2) :
    ∃ z ∈ closedBall x R, z ∈ closedBall y h ∧ difference w v h y = second w v z := by
  obtain ⟨s,hs,he⟩ := second_diff_eq_quadForm_hessian (v := v) hh
    (fun s hs => hw.twice (shift_mem hy hv hhR hs))
  have hs' := Ioo_subset_Icc_self hs
  refine ⟨_,shift_mem hy hv hhR hs',?_,?_⟩
  · rw [mem_closedBall,shift_dist y hv]
    exact abs_le.mpr hs'
  · rw [second,← he]
    simp only [difference,Pi.smul_apply,Pi.add_apply,smul_eq_mul,neg_smul,Pi.neg_apply,sub_eq_add_neg]
    ring

private theorem translate_hessian (w : E n → ℝ) (y a : E n) :
    hessianMatrix (fun z => w (z+a)) y = hessianMatrix w (y+a) := by
  have he : fderiv ℝ (fun z => w (z+a)) = fun z => fderiv ℝ w (z+a) :=
    funext fun _ => fderiv_comp_add_right a
  ext i j
  rw [hessianMatrix_apply,hessianMatrix_apply,he,fderiv_comp_add_right a]

private theorem contract_add (A B C : M n) :
    contract A (B+C) = contract A B + contract A C := by
  simp only [contract,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

private theorem contract_smul (A B : M n) (a : ℝ) :
    contract A (a • B) = a * contract A B := by
  simp only [contract,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]

theorem Supported.difference (hw : Supported (closedBall x R) l L K β w)
    (hy : y ∈ closedBall x (R/2)) (hv : ‖v‖ = 1) (hh : 0 < h) (hhR : h ≤ R/2)
    (hK : 0 ≤ K) (hβ : 0 < β) :
    ContDiffAt ℝ 2 (Cabre.difference w v h) y ∧
    ∃ A : M n, Coefficients l L 0 A 0 ∧
      -(2 * K * R ^ β / h ^ 2) ≤ contract A (hessianMatrix (Cabre.difference w v h) y) := by
  have huy : y ∈ closedBall x R := closedBall_subset_closedBall (by linarith : R/2 ≤ R) hy
  have h₁ := shift_mem hy hv hhR (right_mem_Icc.mpr (neg_le_self hh.le))
  have h₂ := shift_mem hy hv hhR (left_mem_Icc.mpr (neg_le_self hh.le))
  have hp : ContDiffAt ℝ 2 (fun z => w (z + h • v)) y :=
    (hw.twice h₁).comp y (contDiffAt_id.add contDiffAt_const)
  have hm : ContDiffAt ℝ 2 (fun z => w (z + (-h) • v)) y :=
    (hw.twice h₂).comp y (contDiffAt_id.add contDiffAt_const)
  have hs : ContDiffAt ℝ 2 ((fun z => w (z + h • v)) + (fun z => w (z + (-h) • v))) y :=
    hp.add hm
  have ht : ContDiffAt ℝ 2 ((-2:ℝ) • w) y := (hw.twice huy).const_smul (-2 : ℝ)
  refine ⟨(hs.add ht).const_smul ((h ^ 2)⁻¹),?_⟩
  obtain ⟨A,hA,hS⟩ := hw.support y huy
  refine ⟨A,hA,?_⟩
  have h₃ := hS _ h₁
  have h₄ := hS _ h₂
  rw [dist_comm,shift_dist y hv,abs_of_pos hh] at h₃
  rw [dist_comm,shift_dist y hv,abs_neg,abs_of_pos hh] at h₄
  have h₅ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hh.le (show h ≤ R by linarith) hβ.le) hK
  rw [Cabre.difference,hessianMatrix_smul,hessianMatrix_add hs ht,hessianMatrix_add hp hm,
    hessianMatrix_smul,translate_hessian,translate_hessian,contract_smul,
    contract_add,contract_add,contract_smul,div_eq_inv_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₃,h₄,h₅]) (by positivity)

end ChristoffelMinkowski.Cabre
