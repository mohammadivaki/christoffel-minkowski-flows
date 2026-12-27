module

public import ChristoffelMinkowski.SphericalMoment

/-!
# The local maximum estimate in (6.5)

At a point where the subsolution is close to its upper bound,
apply the weak Harnack inequality to the difference from this
bound. The earlier power mean then controls the value at the
point.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x y : E m}

variable {S : Set (E m × ℝ)} {a : ℝ}

structure Subsolution (S : Set (E m × ℝ)) (l L B : ℝ) (w : E m → ℝ → ℝ) : Prop where
  smooth : ∀ z ∈ S, ContDiffAt ℝ 2 w.uncurry z
  nonneg : ∀ z ∈ S, 0 ≤ w z.1 z.2
  equation : ∀ z ∈ S, ∃ A b, Coefficients l L B A b ∧ operator A b w z.1 z.2 ≤ 0

theorem Subsolution.mono {T} (h : Subsolution S l L B w) (ht : T ⊆ S) :
    Subsolution T l L B w :=
  ⟨fun z hz => h.smooth z (ht hz),fun z hz => h.nonneg z (ht hz),
    fun z hz => h.equation z (ht hz)⟩

theorem Subsolution.gap (h : Subsolution S l L B w) (ha : ∀ z ∈ S, w z.1 z.2 ≤ a) :
    Super S l L B 0 (fun y s => a - w y s) := by
  refine ⟨fun z hz => contDiffAt_const.sub (h.smooth z hz),
    fun z hz => sub_nonneg.mpr (ha z hz),fun z hz => ?_⟩
  obtain ⟨A,b,hc,he⟩ := h.equation z hz
  exact ⟨A,b,hc,by rw [operator_const_sub]; exact neg_le_neg he⟩

def scaleGap (p C : ℝ) := 1 + (2 * 2 ^ p⁻¹ * C)⁻¹

theorem scaleGap_gt (p : ℝ) (hC : 0 < C) : 1 < scaleGap p C :=
  lt_add_of_pos_right _ (by positivity)

theorem Subsolution.compare (hm : 0 < m) (hL : 0 < L) (hp : 0 < p) (hr : 0 < r)
    (h : Subsolution (parabolicCylinder m L x t r) l L B w)
    (ha : ∀ z ∈ parabolicCylinder m L x t r, w z.1 z.2 ≤ a) :
    a ≤ 2 * 2 ^ p⁻¹ * max (meanPower (bottom L x t r) p w ^ p⁻¹)
      (meanPower (bottom L x t r) p (fun y s => a - w y s) ^ p⁻¹) := by
  have g := h.gap ha
  have h₁ := integrableOn_rpow_parabolicBottomCylinder hm hL hr hp h.smooth
  have h₂ := integrableOn_rpow_parabolicBottomCylinder hm hL hr hp g.smooth
  have hv := bottom_volume hm hL x t hr
  have hh := parabolicTimeScale_pos hm hL
  have hm' : 0 < volume.real (bottom L x t r) := by rw [hv]; positivity
  obtain ⟨hl,hu⟩ := ENNReal.toReal_pos_iff.mp hm'
  unfold bottom at hl hu
  obtain ⟨z,hz,hz'⟩ := exists_le_setAverage hl.ne' hu.ne (h₁.add h₂)
  rw [setAverage_add h₁ h₂] at hz'
  have hz'' := parabolicBottomCylinder_subset hm hL x hr hz
  exact power_sum hp (h.nonneg z hz'') (g.nonneg z hz'') (by ring) hz'

theorem Harnack.center_le (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R)
    (h : Subsolution (parabolicCylinder m L x t r) l L B w)
    (hw : 0 < w x t)
    (ha : ∀ z ∈ parabolicCylinder m L x t r, w z.1 z.2 ≤ scaleGap p C * w x t) :
    r ^ (m+2) * parabolicTimeScale m L * w x t ^ p ≤
      (2 * 2 ^ p⁻¹) ^ p * moment (bottom L x t r) p w := by
  let K : ℝ := 2 * 2 ^ p⁻¹
  have hk : 0 < K := by unfold K; positivity
  have hc := H.constant
  have hp := H.exponent.1
  have hh := parabolicTimeScale_pos hm hL
  have ht : (x,t) ∈ parabolicTopCylinder m L x t r := by
    rw [mem_parabolicTopCylinder]
    exact ⟨mem_closedBall_self (by positivity),sub_le_self _ (by positivity),le_rfl⟩
  let a := scaleGap p C * w x t
  have h₁ : meanPower (bottom L x t r) p (fun y s => a - w y s) ^ p⁻¹ ≤
      C * (a - w x t) := by
    simpa only [a,bottom,mul_zero,add_zero] using H.estimate hr hrR le_rfl (h.gap ha) (x,t) ht
  have h₂ : K * (C * (a - w x t)) = w x t := by
    change K * (C * ((1+(K*C)⁻¹)*w x t-w x t)) = w x t
    field_simp
    ring
  have h₃ : w x t < a := lt_mul_of_one_lt_left hw (scaleGap_gt _ hc)
  have he := h.compare hm hL hp hr ha

  have h₄ : w x t ≤ K * meanPower (bottom L x t r) p w ^ p⁻¹ := by
    rw [mul_max_of_nonneg _ _ (by positivity)] at he
    rcases le_max_iff.mp he with h' | h'
    · exact h₃.le.trans h'
    · exact (h₃.not_ge (h'.trans ((mul_le_mul_of_nonneg_left h₁ hk.le).trans_eq h₂))).elim
  have hn : 0 ≤ meanPower (bottom L x t r) p w := by
    apply average_nonneg_of_ae
    filter_upwards [ae_restrict_mem (bottom_measurable L x t hr)] with z hz
    exact Real.rpow_nonneg (h.nonneg z (parabolicBottomCylinder_subset hm hL x hr hz)) _
  have hx := Real.rpow_le_rpow hw.le h₄ hp.le
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg hn _),Real.rpow_inv_rpow hn hp.ne',
    mean_eq hm hL x t hr,← mul_div_assoc] at hx
  rw [mul_comm _ (w x t ^ p)]
  exact (le_div_iff₀ (by positivity)).mp hx

end ChristoffelMinkowski.Parabolic
