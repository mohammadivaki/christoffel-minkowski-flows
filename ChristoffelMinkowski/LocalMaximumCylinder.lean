module

public import ChristoffelMinkowski.ParabolicMaximum

/-!
# The local maximum principle for every positive exponent

For (6.5) we use the exponent p for the subsolution w and the weak
Harnack exponent q for a − w. At every point at least one of these
functions is at least a/2. Integration on the earlier cylinder bounds
a by one of the two power means. Near a maximum of w the weak Harnack
inequality excludes the second alternative.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L B t p q C R r a : ℝ} {w : E m → ℝ → ℝ} {x : E m}

private theorem half_power {u : ℝ} (hp : 0 < p) (ha : 0 < a)
    (h : (a/2)^p ≤ 2*u) : a ≤ 2 * 2 ^ p⁻¹ * u ^ p⁻¹ := by
  have hn : 0 ≤ (a/2)^p := by positivity
  have hu : 0 ≤ u := by linarith
  have hv := Real.rpow_le_rpow hn h (inv_pos.mpr hp).le
  rw [Real.rpow_rpow_inv (by positivity) hp.ne',Real.mul_rpow (by norm_num) hu] at hv
  linarith

theorem Subsolution.compare_powers (hm : 0 < m) (hL : 0 < L)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : Subsolution (parabolicCylinder m L x t r) l L B w)
    (ha : 0 < a) (hu : ∀ z ∈ parabolicCylinder m L x t r, w z.1 z.2 ≤ a) :
    a ≤ 2 * 2 ^ p⁻¹ * meanPower (bottom L x t r) p w ^ p⁻¹ ∨
    a ≤ 2 * 2 ^ q⁻¹ * meanPower (bottom L x t r) q (fun y s => a - w y s) ^ q⁻¹ := by
  let X := (a/2)^p
  let Y := (a/2)^q
  have hX : 0 < X := by unfold X; positivity
  have hY : 0 < Y := by unfold Y; positivity
  have hg := h.gap hu
  have hi := integrableOn_rpow_parabolicBottomCylinder hm hL hr hp h.smooth
  have hj := integrableOn_rpow_parabolicBottomCylinder hm hL hr hq hg.smooth
  have ht := parabolicTimeScale_pos hm hL
  have hv : 0 < volume.real (bottom L x t r) := by
    rw [bottom_volume hm hL x t hr]
    positivity
  obtain ⟨hl,hr'⟩ := ENNReal.toReal_pos_iff.mp hv
  unfold bottom at hl hr'
  obtain ⟨z,hz,havg⟩ := exists_le_setAverage hl.ne' hr'.ne
    ((hi.mul_const Y).add (hj.mul_const X))
  rw [setAverage_add (hi.mul_const Y) (hj.mul_const X),average_mul_const,average_mul_const] at havg
  have hz' := parabolicBottomCylinder_subset hm hL x hr hz
  have hf := h.nonneg z hz'
  have hg' := hg.nonneg z hz'
  have hxy : X * Y ≤ w z.1 z.2 ^ p * Y + (a - w z.1 z.2) ^ q * X := by
    rcases le_total (a/2) (w z.1 z.2) with he | he
    · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) he hp.le) hY.le).trans
        (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hg' _) hX.le))
    · rw [mul_comm X Y]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
        (show a/2 ≤ a - w z.1 z.2 by linarith) hq.le) hX.le).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hf _) hY.le))
  let u := meanPower (bottom L x t r) p w
  let v := meanPower (bottom L x t r) q (fun y s => a - w y s)
  have he : X * Y ≤ u * Y + v * X := hxy.trans havg
  rcases le_or_gt X (2*u) with hx | hx
  · exact Or.inl (half_power hp ha hx)
  · right
    apply half_power hq ha
    change Y ≤ 2*v
    apply le_of_mul_le_mul_right _ hX
    linarith only [he,mul_lt_mul_of_pos_right hx hY]

theorem Harnack.center_le_power (H : Harnack m l L B q C R) (hm : 0 < m)
    (hL : 0 < L) (hp : 0 < p) (hr : 0 < r) (hrR : r ≤ R)
    (h : Subsolution (parabolicCylinder m L x t r) l L B w)
    (hw : 0 < w x t)
    (ha : ∀ z ∈ parabolicCylinder m L x t r, w z.1 z.2 ≤ scaleGap q C * w x t) :
    r ^ (m+2) * parabolicTimeScale m L * w x t ^ p ≤
      (2 * 2 ^ p⁻¹) ^ p * moment (bottom L x t r) p w := by
  let K : ℝ := 2 * 2 ^ q⁻¹
  have hk : 0 < K := by unfold K; positivity
  have hc := H.constant
  have htau := parabolicTimeScale_pos hm hL
  have ht : (x,t) ∈ parabolicTopCylinder m L x t r := by
    rw [mem_parabolicTopCylinder]
    exact ⟨mem_closedBall_self (by positivity),sub_le_self _ (by positivity),le_rfl⟩
  let a := scaleGap q C * w x t
  have h₁ : meanPower (bottom L x t r) q (fun y s => a - w y s) ^ q⁻¹ ≤
      C * (a - w x t) := by
    simpa only [a,bottom,mul_zero,add_zero] using H.estimate hr hrR le_rfl (h.gap ha) (x,t) ht
  have h₂ : K * (C * (a - w x t)) = w x t := by
    change K * (C * ((1+(K*C)⁻¹)*w x t-w x t)) = w x t
    field_simp
    ring
  have h₃ : w x t < a := lt_mul_of_one_lt_left hw (scaleGap_gt _ hc)
  have h₄ : w x t ≤ 2 * 2 ^ p⁻¹ * meanPower (bottom L x t r) p w ^ p⁻¹ := by
    rcases h.compare_powers hm hL hp H.exponent.1 hr (hw.trans h₃) ha with h' | h'
    · exact h₃.le.trans h'
    · exact (h₃.not_ge (h'.trans ((mul_le_mul_of_nonneg_left h₁ hk.le).trans_eq h₂))).elim
  have hn : 0 ≤ meanPower (bottom L x t r) p w := by
    apply average_nonneg_of_ae
    filter_upwards [ae_restrict_mem (bottom_measurable L x t hr)] with z hz
    exact Real.rpow_nonneg (h.nonneg z (parabolicBottomCylinder_subset hm hL x hr hz)) _
  have hx := Real.rpow_le_rpow hw.le h₄ hp.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn _),Real.rpow_inv_rpow hn hp.ne',
    mean_eq hm hL x t hr,← mul_div_assoc] at hx
  rw [mul_comm _ (w x t ^ p)]
  exact (le_div_iff₀ (by positivity)).mp hx

end ChristoffelMinkowski.Parabolic
