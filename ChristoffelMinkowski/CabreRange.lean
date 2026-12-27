module

public import ChristoffelMinkowski.CabreSupport

/-!
# Oscillations of directional second derivatives on closed balls
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

def high (w : E n → ℝ) (x : E n) (r : ℝ) (v : E n) :=
  sSup (second w v '' closedBall x r)

def low (w : E n → ℝ) (x : E n) (r : ℝ) (v : E n) :=
  sInf (second w v '' closedBall x r)

theorem Supported.high_eq (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) (v : E n) :
    ∃ y ∈ closedBall x r, high w x r v = second w v y :=
  (isCompact_closedBall _ _).exists_sSup_image_eq ⟨x,mem_closedBall_self hr⟩
    ((hw.continuous v).mono (closedBall_subset_closedBall hrR))

theorem Supported.low_eq (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) (v : E n) :
    ∃ y ∈ closedBall x r, low w x r v = second w v y :=
  (isCompact_closedBall _ _).exists_sInf_image_eq ⟨x,mem_closedBall_self hr⟩
    ((hw.continuous v).mono (closedBall_subset_closedBall hrR))

theorem Supported.range (hw : Supported (closedBall x R) l L K β w)
    (hrR : r ≤ R) (hy : y ∈ closedBall x r) (v : E n) :
    second w v y ∈ Icc (low w x r v) (high w x r v) := by
  have hc := (isCompact_closedBall x r).image_of_continuousOn
    ((hw.continuous v).mono (closedBall_subset_closedBall hrR))
  exact ⟨csInf_le hc.bddBelow (mem_image_of_mem _ hy),le_csSup hc.bddAbove
    (mem_image_of_mem _ hy)⟩

theorem Supported.ordered (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) (v : E n) :
    low w x R v ≤ low w x r v ∧ low w x r v ≤ high w x r v ∧
    high w x r v ≤ high w x R v := by
  obtain ⟨y,hy,he⟩ := hw.high_eq hr hrR v
  obtain ⟨z,hz,hf⟩ := hw.low_eq hr hrR v
  have hi := closedBall_subset_closedBall (x := x) hrR
  exact ⟨(hw.range le_rfl (hi hz) v).1.trans_eq hf.symm,
    (hw.range hrR hy v).1.trans_eq he.symm,he.trans_le (hw.range le_rfl (hi hy) v).2⟩

def Frame.osc (F : Frame n l L) (w : E n → ℝ) (x : E n) (r : ℝ) :=
  ∑ i, (high w x r (F.γ i) - low w x r (F.γ i))

def Frame.gap (F : Frame n l L) (w : E n → ℝ) (x : E n) (R r : ℝ) :=
  ∑ i, (high w x R (F.γ i) - high w x r (F.γ i))

variable (F : Frame n l L)

theorem Frame.osc_nonneg (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) : 0 ≤ F.osc w x r :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hw.ordered hr hrR _).2.1

theorem Frame.gap_nonneg (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) : 0 ≤ F.gap w x R r :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hw.ordered hr hrR _).2.2

theorem Frame.high_sub_le (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) (i : Fin F.N) :
    high w x R (F.γ i) - high w x r (F.γ i) ≤ F.gap w x R r :=
  Finset.single_le_sum (f := fun j => high w x R (F.γ j) - high w x r (F.γ j))
    (fun _ _ => sub_nonneg.mpr (hw.ordered hr hrR _).2.2) (Finset.mem_univ _)

theorem Frame.gap_le (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R) : F.gap w x R r ≤ F.osc w x R - F.osc w x r := by
  rw [osc,osc,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by linarith [(hw.ordered hr hrR (F.γ i)).1]

theorem Frame.pair (hw : Supported (closedBall x R) l L K β w)
    (hrR : r ≤ R) {z : E n} (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r)
    (i : Fin F.N) : |second w (F.γ i) y - second w (F.γ i) z| ≤ F.osc w x r := by
  have hr := dist_nonneg.trans (mem_closedBall.mp hy)
  have he := hw.range hrR hy (F.γ i)
  have hf := hw.range hrR hz (F.γ i)
  apply le_trans _ (Finset.single_le_sum (f := fun j => high w x r (F.γ j) - low w x r (F.γ j))
    (fun _ _ => sub_nonneg.mpr (hw.ordered hr hrR _).2.1) (Finset.mem_univ i))
  exact abs_le.mpr ⟨by linarith [hf.2,he.1],by linarith [he.2,hf.1]⟩

theorem Frame.osc_le (hw : Supported (closedBall x R) l L K β w)
    (hr : 0 ≤ r) (hrR : r ≤ R)
    (hb : ∀ i : Fin F.N, ∀ y ∈ closedBall x r, ∀ z ∈ closedBall x r,
      second w (F.γ i) y - second w (F.γ i) z ≤ D) :
    F.osc w x r ≤ (F.N : ℝ) * D := by
  rw [show (F.N : ℝ) * D = ∑ _ : Fin F.N, D by simp]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨y,hy,he⟩ := hw.high_eq hr hrR (F.γ i)
  obtain ⟨z,hz,hf⟩ := hw.low_eq hr hrR (F.γ i)
  rw [he,hf]
  exact hb i y hy z hz

end ChristoffelMinkowski.Cabre
