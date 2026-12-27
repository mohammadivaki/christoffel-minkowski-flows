module

public import ChristoffelMinkowski.ShortContraction
public import TauCeti.Analysis.Holder.Postcomposition
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth dependence of the speed on Hölder fields

After a cutoff in the finite-dimensional space of spatial derivatives,
the bounds on postcomposition are uniform in the time interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace ChristoffelMinkowski.Short

open TauCeti

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem compact_lip {F : E → Y} (hs : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ∃ B, LipschitzWith B F := by
  obtain ⟨B,hB,h⟩ := hc.exists_bound_iteratedFDeriv hs 1
  refine ⟨⟨B,hB⟩,lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by simp)) ?_⟩
  intro x
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ F x‖ ≤ B
  rw [← norm_iteratedFDeriv_one]
  exact h 1 le_rfl _

structure Post {X : Type} [MetricSpace X] {α : ℝ≥0} (F : E → Y) (M L : ℝ)
    (P : HolderSpace α X E → HolderSpace α X Y) : Prop where
  smooth : ContDiff ℝ ∞ P
  value : ∀ u p, P u p = F (u p)
  rate : ∀ z u p, fderiv ℝ P z u p = fderiv ℝ F (z p) (u p)
  derivative : ∀ z, ‖z‖ ≤ M → ‖fderiv ℝ P z‖ ≤ L
  variation : ∀ z, ‖z‖ ≤ M → ∀ u, ‖fderiv ℝ P u - fderiv ℝ P z‖ ≤ L * ‖u - z‖

theorem post_exists {F : E → Y} (hs : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (X : Type) (_ : MetricSpace X),
      ∃ P : HolderSpace α X E → HolderSpace α X Y, Post F M L P := by
  have hd := hs.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  obtain ⟨B,hB⟩ := compact_lip hs hc
  obtain ⟨C,hC⟩ := compact_lip hd (hc.fderiv ℝ)
  obtain ⟨D,hD⟩ := compact_lip he ((hc.fderiv ℝ).fderiv ℝ)
  let L := max (‖fderiv ℝ F 0‖ + (C:ℝ) * M) (2 * (C:ℝ) + (D:ℝ) * M)
  have hL : 0 < L + 1 := add_pos_of_nonneg_of_pos
    ((show 0 ≤ ‖fderiv ℝ F 0‖ + (C:ℝ) * M by positivity).trans (le_max_left _ _)) zero_lt_one
  refine ⟨L + 1,hL,?_⟩
  intro α X inst
  let P := HolderSpace.compLeft (α := α) (X := X) F hB
  let A := (ContinuousLinearMap.id ℝ (E →L[ℝ] Y)).compHolder₂ (α := α) (X := X)
  let dP := HolderSpace.compLeft (α := α) (X := X) (fderiv ℝ F) hC
  have hA : ‖A‖ ≤ 1 := (ContinuousLinearMap.norm_compHolder₂_le _).trans
    ContinuousLinearMap.norm_id_le
  have hf (u) : fderiv ℝ P u = A (dP u) := congrFun
    (HolderSpace.fderiv_compLeft hB (hs.of_le (by simp)) hC hD) u
  have hl : L ≤ L + 1 := le_add_of_nonneg_right zero_le_one
  refine ⟨P,⟨HolderSpace.contDiff_infty_compLeft hB hs ?_,
    HolderSpace.compLeft_apply _ _,?_,?_,?_⟩⟩
  · intro i _
    obtain ⟨C,_,hb⟩ := hc.exists_bound_iteratedFDeriv hs i
    exact ⟨C,hb i le_rfl⟩
  · intro z u p
    rw [hf]
    simp only [A,dP,ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.id_apply,HolderSpace.compLeft_apply]
  · intro z hz
    rw [hf]
    have hb := A.le_of_opNorm_le hA (dP z)
    rw [one_mul] at hb
    exact hb.trans ((HolderSpace.norm_compLeft_le _ _ _).trans
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hz C.2)).trans
        ((le_max_left _ _).trans hl)))
  · intro z hz u
    rw [hf,hf,← map_sub]
    have hb := A.le_of_opNorm_le hA (dP u - dP z)
    rw [one_mul] at hb
    have hh := HolderSpace.norm_compLeft_add_sub_compLeft_le hC
      (hd.differentiable (by simp)) hD z (u - z)
    rw [add_sub_cancel] at hh
    exact hb.trans (hh.trans (mul_le_mul_of_nonneg_right
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hz D.2)).trans
        ((le_max_right _ _).trans hl)) (norm_nonneg _)))

theorem Post.frozen {X : Type} [MetricSpace X] {α : ℝ≥0} {F : E → Y} {M L K : ℝ}
    {P : HolderSpace α X E → HolderSpace α X Y} (h : Post F M L P)
    {W : HolderSpace α X Y →L[ℝ] HolderSpace α X E} (hW : ‖W‖ ≤ K)
    {z : HolderSpace α X E} (hz : ‖z‖ ≤ M) : Contraction.Frozen P z W K L :=
  ⟨h.smooth,hW,h.derivative z hz,h.variation z hz⟩

end ChristoffelMinkowski.Short

