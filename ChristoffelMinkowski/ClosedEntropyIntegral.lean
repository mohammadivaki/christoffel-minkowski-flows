module

public import ChristoffelMinkowski.EntropyExistence
public import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Entropy on the closed body in Lemma 7.1

The integrands on p. 2391 have value +∞ where the translated support
vanishes. We integrate the positive and negative parts separately.
The negative part is bounded by the positive part of the gap, and its
integral is finite. Thus the entropy is finite exactly when the gap is
positive almost everywhere and the corresponding real integrand is
integrable. In particular a zero on a null set need not cause divergence.

For k > 1 the power in the paper has no factor 1 / (k − 1). We relate
the integral on the interior to the normalization in Homotopy.energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Metric Topology
open scoped RealInnerProductSpace ENNReal

namespace ChristoffelMinkowski.Approximation

open Homotopy WeakLimit

/-- The formula on positive arguments, with the normalization of p. 2391. -/
def entropyKernel (k : ℕ) (r : ℝ) : ℝ :=
  if k = 1 then -Real.log r else (r ^ (k - 1))⁻¹

/-- The extended integrand on the closed body. -/
def extendedKernel (k : ℕ) (r : ℝ) : EReal :=
  if 0 < r then (entropyKernel k r : EReal) else ⊤

@[simp] theorem extendedKernel_zero (k : ℕ) : extendedKernel k 0 = ⊤ := by
  simp [extendedKernel]

theorem extendedKernel_log {r : ℝ} (hr : 0 < r) :
    extendedKernel 1 r = ((-Real.log r : ℝ) : EReal) := by
  simp only [extendedKernel, hr, ite_true, entropyKernel]

theorem extendedKernel_power {k : ℕ} (hk : 1 < k) {r : ℝ} (hr : 0 < r) :
    extendedKernel k r = (((r ^ (k - 1))⁻¹ : ℝ) : EReal) := by
  simp only [extendedKernel, hr, ite_true, entropyKernel, ite_eq_right hk.ne']

theorem measurable_entropyKernel (k : ℕ) : Measurable (entropyKernel k) := by
  unfold entropyKernel
  split_ifs <;> fun_prop

theorem measurable_extendedKernel (k : ℕ) : Measurable (extendedKernel k) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_entropyKernel k).coe_real_ereal measurable_const

theorem kernel_neg_le (k : ℕ) (r : ℝ) :
    (-(extendedKernel k r)).toENNReal ≤ ENNReal.ofReal r := by
  by_cases hr : 0 < r
  · rw [extendedKernel, ite_eq_left hr, ← EReal.coe_neg, EReal.real_coe_toENNReal]
    apply ENNReal.ofReal_le_ofReal
    unfold entropyKernel
    split_ifs
    · rw [neg_neg]
      exact Real.log_le_self hr.le
    · exact (neg_nonpos.mpr (by positivity)).trans hr.le
  · rw [extendedKernel, ite_eq_right hr, EReal.neg_top, EReal.toENNReal_bot]
    exact zero_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (μ : Measure (Sphere E)) {k : ℕ} {h : Sphere E → ℝ} {z : E}

/-- The extended real integral in the minimization over the whole body Lτ. -/
def closedEnergy (k : ℕ) (h : Sphere E → ℝ) (z : E) : EReal :=
  ((∫⁻ u, (extendedKernel k (gap h z u)).toENNReal ∂μ) : EReal) -
    ((∫⁻ u, (-(extendedKernel k (gap h z u))).toENNReal ∂μ) : EReal)

/-- When the integral is finite, one may evaluate the ordinary integral
using the formula on the set where the translated support is positive. -/
theorem closedEnergy_eq_integral (hp : ∀ᵐ u ∂μ, 0 < gap h z u)
    (hi : Integrable (fun u => entropyKernel k (gap h z u)) μ) :
    closedEnergy μ k h z = ↑(∫ u, entropyKernel k (gap h z u) ∂μ) := by
  have ha : (∫⁻ u, (extendedKernel k (gap h z u)).toENNReal ∂μ) =
      ∫⁻ u, ENNReal.ofReal (entropyKernel k (gap h z u)) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hp] with u hu
    rw [extendedKernel, ite_eq_left hu, EReal.real_coe_toENNReal]
  have hb : (∫⁻ u, (-(extendedKernel k (gap h z u))).toENNReal ∂μ) =
      ∫⁻ u, ENNReal.ofReal (-entropyKernel k (gap h z u)) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hp] with u hu
    rw [extendedKernel, ite_eq_left hu, ← EReal.coe_neg, EReal.real_coe_toENNReal]
  have hneg : Integrable (fun u => -entropyKernel k (gap h z u)) μ := hi.neg
  rw [closedEnergy, ha, hb, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    EReal.coe_sub, EReal.coe_ennreal_toReal hi.lintegral_lt_top.ne,
    EReal.coe_ennreal_toReal hneg.lintegral_lt_top.ne]

variable [FiniteDimensional ℝ E] [BorelSpace E] [IsFiniteMeasure μ]

theorem closedEnergy_neg_part_lt_top (hc : Continuous h) (k : ℕ) (z : E) :
    (∫⁻ u, (-(extendedKernel k (gap h z u))).toENNReal ∂μ) < ∞ := by
  have hg : Continuous (gap h z) := hc.sub (continuous_const.inner continuous_subtypeVal)
  exact lt_of_le_of_lt (lintegral_mono fun u => kernel_neg_le k (gap h z u))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)).lintegral_lt_top

/-- A finite value excludes a positive-measure set of contact normals.
Finiteness also controls the singularity in a neighborhood of contact. -/
theorem closedEnergy_lt_top_iff (hc : Continuous h) :
    closedEnergy μ k h z < ⊤ ↔
      (∀ᵐ u ∂μ, 0 < gap h z u) ∧ Integrable (fun u => entropyKernel k (gap h z u)) μ := by
  constructor
  · intro hn
    have hg : Continuous (gap h z) := hc.sub (continuous_const.inner continuous_subtypeVal)
    let p (u) := (extendedKernel k (gap h z u)).toENNReal
    let q (u) := (-(extendedKernel k (gap h z u))).toENNReal
    have hm : Measurable p := ((measurable_extendedKernel k).comp hg.measurable).ereal_toENNReal
    have hq : (∫⁻ u, q u ∂μ) < ∞ := closedEnergy_neg_part_lt_top μ hc k z
    have hfin : (∫⁻ u, p u ∂μ) ≠ ∞ := by
      intro he
      change ((∫⁻ u, p u ∂μ) : EReal) - ((∫⁻ u, q u ∂μ) : EReal) < ⊤ at hn
      rw [he, EReal.coe_ennreal_top, EReal.top_sub
        (EReal.coe_ennreal_eq_top_iff.not.mpr hq.ne)] at hn
      exact lt_irrefl _ hn
    have hp : ∀ᵐ u ∂μ, 0 < gap h z u := by
      filter_upwards [ae_lt_top hm hfin] with u hu
      by_contra h
      rw [show p u = ∞ by simp [p,extendedKernel,h]] at hu
      exact lt_irrefl _ hu
    refine ⟨hp, ((measurable_entropyKernel k).comp hg.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hsum : (∫⁻ u, p u + q u ∂μ) < ∞ := by
      rw [lintegral_add_left hm]
      exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hfin, hq⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hsum
    filter_upwards [hp] with u hu
    simp only [p, q, extendedKernel, ite_eq_left hu, ← EReal.coe_neg,
      EReal.real_coe_toENNReal, Real.norm_eq_abs]
    rcases le_total 0 (entropyKernel k (gap h z u)) with hr | hr
    · rw [abs_of_nonneg hr]
      exact le_self_add
    · rw [abs_of_nonpos hr]
      exact le_add_self
  · rintro ⟨hp,hi⟩
    rw [closedEnergy_eq_integral μ hp hi]
    exact EReal.coe_lt_top _

/-- The finite integral depends only on the expression on positive gaps. -/
theorem closedEnergy_eq_setIntegral (hc : Continuous h) (hf : closedEnergy μ k h z < ⊤) :
    closedEnergy μ k h z =
      ↑(∫ u in {u | 0 < gap h z u}, entropyKernel k (gap h z u) ∂μ) := by
  obtain ⟨hp,hi⟩ := (closedEnergy_lt_top_iff μ hc).mp hf
  have ha : ∀ᵐ u ∂μ, u ∈ {u | 0 < gap h z u} := hp
  rw [Measure.restrict_eq_self_of_ae_mem ha]
  exact closedEnergy_eq_integral μ hp hi

/-- Divergence on the closed body includes a contact set of positive
measure, even if the formula restricted to positive gaps is integrable. -/
theorem closedEnergy_eq_top_iff (hc : Continuous h) (hz : z ∈ body h) :
    closedEnergy μ k h z = ⊤ ↔
      0 < μ {u | gap h z u = 0} ∨
        ¬ IntegrableOn (fun u => entropyKernel k (gap h z u)) {u | 0 < gap h z u} μ := by
  have he : {u | ¬ 0 < gap h z u} = {u | gap h z u = 0} := by
    ext u
    have hu : 0 ≤ gap h z u := sub_nonneg.mpr (hz u)
    change (¬ 0 < gap h z u) ↔ gap h z u = 0
    rw [not_lt]
    exact ⟨fun h => le_antisymm h hu, fun h => h.le⟩
  rw [← not_lt_top_iff, closedEnergy_lt_top_iff μ hc, ae_iff, he, not_and_or, pos_iff_ne_zero]
  by_cases hz' : μ {u | gap h z u = 0} = 0
  · have ha : ∀ᵐ u ∂μ, u ∈ {u | 0 < gap h z u} := by
      change ∀ᵐ u ∂μ, 0 < gap h z u
      rw [ae_iff,he]
      exact hz'
    rw [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ha]
  · exact iff_of_true (Or.inl hz') (Or.inl hz')

theorem closedEnergy_ne_bot (hc : Continuous h) :
    closedEnergy μ k h z ≠ ⊥ := by
  rcases eq_or_lt_of_le (le_top : closedEnergy μ k h z ≤ ⊤) with he | hl
  · rw [he]
    exact top_ne_bot
  obtain ⟨hp,hi⟩ := (closedEnergy_lt_top_iff μ hc).mp hl
  rw [closedEnergy_eq_integral μ hp hi]
  exact EReal.coe_ne_bot _

/-- The factor omitted when differentiating the power integral. -/
def entropyFactor (k : ℕ) : ℝ := if k = 1 then 1 else ((k - 1 : ℕ) : ℝ)

theorem entropyFactor_pos (hk : 0 < k) : 0 < entropyFactor k := by
  unfold entropyFactor
  split_ifs
  · exact zero_lt_one
  · exact Nat.cast_pos.mpr (by omega)

theorem entropyKernel_eq (hk : 0 < k) (r : ℝ) :
    entropyKernel k r = entropyFactor k * potential k r := by
  have hf := (entropyFactor_pos hk).ne'
  unfold entropyKernel entropyFactor potential at *
  split_ifs at * with h
  · rw [one_mul]
  · field_simp

theorem integrable_entropyKernel (hk : 0 < k) (hc : Continuous h) (hz : z ∈ interior (body h)) :
    Integrable (fun u => entropyKernel k (gap h z u)) μ := by
  have hg : Continuous (gap h z) := hc.sub (continuous_const.inner continuous_subtypeVal)
  have hp := continuous_potential k hg ((mem_interior_iff hc).mp hz)
  simp_rw [entropyKernel_eq hk]
  exact (hp.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _

theorem closedEnergy_interior (hk : 0 < k) (hc : Continuous h) (hz : z ∈ interior (body h)) :
    closedEnergy μ k h z = ↑(entropyFactor k * energy μ k h z) := by
  rw [closedEnergy_eq_integral μ (Eventually.of_forall ((mem_interior_iff hc).mp hz))
    (integrable_entropyKernel μ hk hc hz)]
  simp_rw [entropyKernel_eq hk, integral_const_mul, energy]

theorem closedEnergy_interior_log (hc : Continuous h) (hz : z ∈ interior (body h)) :
    closedEnergy μ 1 h z = ↑(∫ u, -Real.log (gap h z u) ∂μ) := by
  simpa only [entropyKernel, ite_true] using
    closedEnergy_eq_integral μ (Eventually.of_forall ((mem_interior_iff hc).mp hz))
      (integrable_entropyKernel μ zero_lt_one hc hz)

theorem closedEnergy_interior_power (hk : 1 < k) (hc : Continuous h)
    (hz : z ∈ interior (body h)) :
    closedEnergy μ k h z = ↑(∫ u, (gap h z u ^ (k - 1))⁻¹ ∂μ) := by
  simpa only [entropyKernel, ite_eq_right hk.ne'] using
    closedEnergy_eq_integral μ (Eventually.of_forall ((mem_interior_iff hc).mp hz))
      (integrable_entropyKernel μ (zero_lt_one.trans hk) hc hz)

end ChristoffelMinkowski.Approximation
