module

public import ChristoffelMinkowski.ParabolicMaximum

/-!
# The maximum of a time-weighted power of the speed

At the maximum use a radius proportional to the elapsed time.
The volume of the averaging cylinder then cancels the time weight.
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

variable {ρ : ℝ}

def leftFactor (m : ℕ) (L ρ : ℝ) := 1 - 8 * parabolicTimeScale m L * ρ ^ 2

structure SmallRadius (m : ℕ) (L R p C ρ : ℝ) : Prop where
  pos : 0 < ρ
  radius : ρ ≤ R
  space : 10 * √(m:ℝ) * ρ < 1 / 2
  time : 0 < leftFactor m L ρ
  gain : 1 ≤ leftFactor m L ρ ^ (m+2) * scaleGap p C ^ p

theorem Harnack.small (H : Harnack m l L B p C R) : ∃ ρ, SmallRadius m L R p C ρ := by
  have hc : Continuous (leftFactor m L) := by unfold leftFactor; fun_prop
  have ht : ∀ᶠ ρ in 𝓝 (0:ℝ), 0 < leftFactor m L ρ :=
    (hc.tendsto 0).eventually_const_lt (by simp [leftFactor])
  have hg : ∀ᶠ ρ in 𝓝 (0:ℝ), 1 < leftFactor m L ρ ^ (m+2) * scaleGap p C ^ p :=
    (((hc.pow (m+2)).mul (continuous_const (y := scaleGap p C ^ p))).tendsto 0).eventually_const_lt
      (by simpa [leftFactor] using Real.one_lt_rpow (scaleGap_gt _ H.constant) H.exponent.1)
  have hs : ∀ᶠ ρ in 𝓝 (0:ℝ), 10 * √(m:ℝ) * ρ < 1 / 2 :=
    ((continuous_const.mul continuous_id).tendsto 0).eventually_lt_const (by simp)
  have hh : ∀ᶠ ρ in 𝓝 (0:ℝ), SmallRadius m L R p C ρ ∨ ρ ≤ 0 := by
    filter_upwards [ht,hg,hs,eventually_lt_nhds H.radius] with ρ h₁ h₂ h₃ h₄
    exact (lt_or_ge 0 ρ).imp (fun h => ⟨h,h₄.le,h₃,h₁,h₂.le⟩) id
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,h,h'⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ρ,h'.resolve_right h.not_ge⟩

theorem SmallRadius.inside (H : SmallRadius (n+1) L R p C ρ) (hL : 0 < L)
    (ht : t ∈ Ioc s (s+1)) (u : Directions n) {z : Ambient n × ℝ}
    (hz : z ∈ parabolicCylinder (n+1) L u.val t (ρ * (t-s))) :
    z.1 ∈ tube n ∧ z.2 ∈ Ioc s t ∧ leftFactor (n+1) L ρ * (t-s) ≤ z.2-s := by
  have hm := Nat.succ_pos n
  have ha := parabolicTimeScale_pos hm hL
  have hd : 0 < t-s := sub_pos.mpr ht.1
  have hd' : t-s ≤ 1 := by linarith [ht.2]
  have hr : ρ * (t-s) ≤ ρ := mul_le_of_le_one_right H.pos.le hd'
  rw [mem_parabolicCylinder] at hz
  have hh : leftFactor (n+1) L ρ * (t-s) ≤ z.2-s := by
    have h₀ := mul_le_mul_of_nonneg_left (show (t-s)^2 ≤ t-s by nlinarith)
      (show 0 ≤ 8*parabolicTimeScale (n+1) L * ρ^2 by positivity)
    unfold leftFactor
    linarith only [h₀,hz.2.1]
  have hl := (mul_pos H.time hd).trans_le hh
  refine ⟨?_,⟨by linarith,hz.2.2⟩,hh⟩
  have hb : |‖z.1‖ - ‖u.val‖| < 1 / 2 :=
    (abs_norm_sub_norm_le z.1 u.val).trans_lt (by
      rw [← dist_eq_norm]
      exact (mem_closedBall.mp hz.1).trans_lt
        ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_lt H.space))
  rw [norm_eq_of_mem_sphere] at hb
  exact ⟨by linarith [(abs_lt.mp hb).1], by linarith [(abs_lt.mp hb).2]⟩

theorem SmallRadius.upper (H : SmallRadius m L R p C ρ) (hp : 0 < p) (hC : 0 < C)
    (ht : s < t) (ha : leftFactor m L ρ * (t-s) ≤ a-s) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : (a-s) ^ (m+2) * u ^ p ≤ (t-s) ^ (m+2) * v ^ p) :
    u ≤ scaleGap p C * v := by
  have hd : 0 < t-s := sub_pos.mpr ht
  have hd' := mul_pos H.time hd
  have hg := zero_lt_one.trans (scaleGap_gt p hC)
  apply (Real.rpow_le_rpow_iff hu (mul_nonneg hg.le hv) hp).mp
  rw [Real.mul_rpow hg.le hv]
  apply le_of_mul_le_mul_left _ (pow_pos hd' (m+2))
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd'.le ha _) (Real.rpow_nonneg hu _)).trans
    (h.trans ?_)
  rw [mul_pow]
  calc
    _ ≤ 1 * ((t-s)^(m+2) * v ^ p) := by rw [one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right H.gain (by positivity)).trans_eq (by ring)

end ChristoffelMinkowski.Parabolic
