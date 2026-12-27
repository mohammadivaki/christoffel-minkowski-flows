module

public import ChristoffelMinkowski.CabreInterior

/-!
# Recovery of the Hessian from the fixed directions
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

def e (i : Fin n) : E n := EuclideanSpace.single i 1

theorem norm_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E n →L[ℝ] G) (hD : 0 ≤ D) (h : ∀ i, ‖A (e i)‖ ≤ D) : ‖A‖ ≤ n * D := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have he : A x = ∑ i, x i • A (e i) := by
    conv_lhs => rw [← single_sum x]
    simp only [map_sum,map_smul,e]
  rw [he]
  apply (norm_sum_le _ _).trans
  have hi (i) : ‖x i • A (e i)‖ ≤ D := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le _ _).trans_eq hx)).trans
      (h i)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i

theorem norm_hessian_sub (hD : 0 ≤ D)
    (h : ∀ i j, |hessianMatrix w y i j - hessianMatrix w x i j| ≤ D) :
    ‖fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) x‖ ≤ n * (n * D) := by
  apply norm_le _ (by positivity)
  intro i
  apply norm_le _ hD
  intro j
  rw [Real.norm_eq_abs]
  have hi := h i j
  rw [hessianMatrix_apply,hessianMatrix_apply] at hi
  exact hi

theorem Frame.entries (F : Frame n l L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : E n → ℝ} {x y : E n} {D : ℝ},
      ContDiffAt ℝ 2 w x → ContDiffAt ℝ 2 w y → 0 ≤ D →
      (∀ i, |second w (F.γ i) y - second w (F.γ i) x| ≤ D) →
      ∀ i j, |hessianMatrix w y i j - hessianMatrix w x i j| ≤ B * D := by
  choose η he using F.recover
  let c (i j : Fin n) := ∑ k, |η i j k|
  have hc (i j) : 0 ≤ c i j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B := ∑ i, ∑ j, c i j
  refine ⟨B,Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc i j,?_⟩
  intro w x y D hx hy hD hd i j
  have hi : c i j ≤ B :=
    (Finset.single_le_sum (f := c i) (fun _ _ => hc i _) (Finset.mem_univ _)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hc _ _) (Finset.mem_univ _))
  rw [he i j _ (hessianMatrix_isSymm hy),he i j _ (hessianMatrix_isSymm hx),
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hi hD)
  unfold c
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hd k) (abs_nonneg _)

theorem Frame.reconstruct (F : Frame n l L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : E n → ℝ} {x y : E n} {D : ℝ},
      ContDiffAt ℝ 2 w x → ContDiffAt ℝ 2 w y → 0 ≤ D →
      (∀ i, |second w (F.γ i) y - second w (F.γ i) x| ≤ D) →
      ‖fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) x‖ ≤ B * D := by
  obtain ⟨B,hB,he⟩ := F.entries
  refine ⟨n * (n * B),by positivity,?_⟩
  intro w x y D hx hy hD hd
  rw [mul_assoc,mul_assoc]
  exact norm_hessian_sub (mul_nonneg hB hD) (he hx hy hD hd)

end ChristoffelMinkowski.Cabre
