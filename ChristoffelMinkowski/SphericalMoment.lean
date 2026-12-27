module

public import ChristoffelMinkowski.AnnularIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Space-time moments of the two exponential multiples of the speed
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ}
    {x y : E m}

open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b d T : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}

structure Angular (s T : ℝ) (w : Ambient n → ℝ → ℝ) (V : ℝ → Directions n → ℝ) : Prop where
  smooth : ∀ t ∈ Icc s T, ∀ x ≠ 0, ContDiffAt ℝ 2 w.uncurry (x,t)
  value : ∀ t ∈ Icc s T, ∀ x ≠ 0, w x t = V t (directionOf x)
  nonneg : ∀ t ∈ Icc s T, ∀ y, 0 ≤ V t y

theorem Angular.on_sphere (h : Angular s T w V) (ht : t ∈ Icc s T) (y : Directions n) :
    w y.val t = V t y := by
  rw [h.value t ht y.val (norm_ne_zero_iff.mp (by simp)),direction_unit]

theorem Angular.cont (h : Angular s T w V) :
    ContinuousOn (fun z : ℝ × Directions n => V z.1 z.2) (Icc s T ×ˢ univ) := by
  have hc : Continuous (fun z : ℝ × Directions n => (z.2.val,z.1)) :=
    (continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst
  refine ContinuousOn.congr (f := w.uncurry ∘ (fun z : ℝ × Directions n => (z.2.val,z.1)))
    (fun z hz => ?_) (fun z hz => (h.on_sphere hz.1 _).symm)
  exact ((h.smooth _ hz.1 z.2.val (norm_ne_zero_iff.mp (by simp))).continuousAt.comp
    (f := fun z : ℝ × Directions n => (z.2.val,z.1)) hc.continuousAt).continuousWithinAt

def sphereMoment (s t p : ℝ) (V : ℝ → Directions n → ℝ) :=
  ∫ z in Ico s t ×ˢ univ, (V z.1 z.2)^p ∂(volume.prod (area n))

theorem Angular.integrable (h : Angular s T w V) (hp : 0 < p) (ha : 0 < a) (ht : t ≤ T) :
    IntegrableOn (fun z : Ambient n × ℝ => w z.1 z.2 ^ p) (shell n a b ×ˢ Ico s t) := by
  let K := closedBall (0 : Ambient n) b ∩ {x | a ≤ ‖x‖}
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hc : ContinuousOn w.uncurry (K ×ˢ Icc s T) :=
    fun z hz => (h.smooth _ hz.2 _ (norm_pos_iff.mp
      (ha.trans_le hz.1.2))).continuousAt.continuousWithinAt
  refine ((hc.rpow_const (p := p) (fun _ _ => Or.inr hp.le)).integrableOn_compact
    (hk.prod isCompact_Icc)).mono_set ?_
  exact fun z hz => ⟨⟨by rw [mem_closedBall,dist_zero_right]; exact hz.1.2.le,hz.1.1⟩,
    hz.2.1,hz.2.2.le.trans ht⟩

theorem Angular.moment_nonneg (h : Angular s T w V) (_hp : 0 < p) (ht : t ≤ T) :
    0 ≤ sphereMoment s t p V := by
  apply setIntegral_nonneg (measurableSet_Ico.prod MeasurableSet.univ)
  exact fun z hz => Real.rpow_nonneg (h.nonneg _ ⟨hz.1.1,hz.1.2.le.trans ht⟩ _) _


theorem Angular.moment_eq (h : Angular s T w V) (hp : 0 < p) (ha : 0 < a) (hab : a < b)
    (ht : t ≤ T) :
    moment (shell n a b ×ˢ Ico s t) p w = shellFactor n a b * sphereMoment s t p V := by
  let f (z : Ambient n × ℝ) := w z.1 z.2 ^ p
  let g (z : ℝ × Directions n) := V z.1 z.2 ^ p
  have hc : ContinuousOn g (Icc s T ×ˢ univ) := h.cont.rpow_const (fun _ _ => Or.inr hp.le)
  have hi : IntegrableOn g (Ico s t ×ˢ univ) (volume.prod (area n)) :=
    (hc.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht)) Subset.rfl)
  have hi' : IntegrableOn f (shell n a b ×ˢ Ico s t) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact h.integrable hp ha ht
  change (∫ z in shell n a b ×ˢ Ico s t, f z) =
    shellFactor n a b * ∫ z in Ico s t ×ˢ univ, g z ∂(volume.prod (area n))
  rw [Measure.volume_eq_prod,← setIntegral_prod_swap _ _ f,setIntegral_prod (fun z => f z.swap) hi'.swap,
    setIntegral_prod _ hi,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ico
  intro u hu
  have hu' : u ∈ Icc s T := ⟨hu.1,hu.2.le.trans ht⟩
  have hg : Continuous (fun y => g (u,y)) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hu',mem_univ _⟩)
  dsimp only
  rw [setIntegral_univ,← shell_integral hg ha hab]
  apply setIntegral_congr_fun (measurable_shell n a b)
  intro x hx
  change w x u ^ p = V u (directionOf x) ^ p
  rw [h.value u hu' x (shell_ne ha hx)]

end ChristoffelMinkowski.Parabolic
