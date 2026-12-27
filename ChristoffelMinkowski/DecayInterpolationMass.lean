module

public import ChristoffelMinkowski.AnnularIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From exponential integral decay to uniform decay

We extend the integrand radially to a fixed annulus. If the function
has size greater than a multiple of r at a unit vector, its Lipschitz
bound gives a lower bound of order r on the ball of radius r.
The integral of its square is then bounded below by a multiple of
r to the power n + 3.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Spherical

open Continuation Continuation.Radial Parabolic

namespace DecayInterpolation

variable {n : ℕ} {r c A B K : ℝ} {f : Ambient n → ℝ} {u : ℝ → Ambient n → ℝ}

theorem eventual_radius (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-c*t) ≤ r := by
  have hh : Tendsto (fun t : ℝ => Real.exp (-c*t)) atTop (𝓝 0) := by
    simp_rw [neg_mul]
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))
  exact hh.eventually (ge_mem_nhds hr)

theorem ball_in_shell (x : Directions n) (hr : r ≤ 1/8) :
    closedBall x.val r ⊆ shell n (3/4) (3/2) := by
  intro y hy
  rw [mem_closedBall,dist_eq_norm] at hy
  have hh := (abs_norm_sub_norm_le y x.val).trans (hy.trans hr)
  rw [norm_eq_of_mem_sphere,abs_le] at hh
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem shell_in_tube : shell n (3/4) (3/2) ⊆ tube n := by
  intro y hy
  exact ⟨lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 3/4) hy.1,
    lt_trans hy.2 (by norm_num)⟩

theorem ball_in_tube (x : Directions n) (hr : r ≤ 1/8) :
    closedBall x.val r ⊆ tube n :=
  (ball_in_shell x hr).trans shell_in_tube

theorem shell_integrable {g : Directions n → ℝ} (hg : Continuous g) :
    IntegrableOn (fun y : Ambient n => g (directionOf y)) (shell n (3/4) (3/2)) := by
  obtain ⟨L,hL⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hh : IntegrableOn (fun _ : Ambient n => L) (ball 0 (3/2)) :=
    integrableOn_const measure_ball_lt_top.ne
  have hs : shell n (3/4) (3/2) ⊆ ball (0 : Ambient n) (3/2) := by
    intro y hy
    rw [mem_ball,dist_zero_right]
    exact hy.2
  exact (hh.mono_set hs).mono' (hg.measurable.comp measurable_direction).aestronglyMeasurable
    (Eventually.of_forall fun _ => hL _ (mem_univ _))

def unitVolume (n : ℕ) := volume.real (ball (0 : Ambient n) 1)

theorem unitVolume_pos (n : ℕ) : 0 < unitVolume n :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

theorem ball_mass (x : Ambient n) (hr : 0 < r) (K : ℝ) :
    (∫ _ in ball x r, (K*r)^2) = K^2 * unitVolume n * r^(n+3) := by
  rw [setIntegral_const,smul_eq_mul,Measure.real,Measure.addHaar_ball_of_pos _ _ hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← Measure.real,
    show Module.finrank ℝ (Ambient n) = n+1 by simp [Ambient],unitVolume]
  ring

theorem lower_mass (x : Directions n) (hr : 0 < r) (hr' : r ≤ 1/8)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hs : ∀ y ∈ tube n, ContDiffAt ℝ ∞ f y)
    (hd : ∀ y ∈ tube n, ‖fderiv ℝ f y‖ ≤ B)
    (h : ∀ y ∈ tube n, f y = f (directionOf y).val)
    (hx : (B+K)*r ≤ ‖f x.val‖) :
    K^2 * unitVolume n * r^(n+3) ≤
      shellFactor n (3/4) (3/2) * ∫ z : Directions n, (f z.val)^2 ∂area n := by
  let g := fun z : Directions n => (f z.val)^2
  have ht := ball_in_tube x hr'
  have hg : Continuous g := by
    apply Continuous.pow
    apply continuous_iff_continuousAt.mpr
    intro z
    have hz := ball_in_tube z hr' (mem_closedBall_self hr.le)
    exact (hs _ hz).continuousAt.comp continuous_subtypeVal.continuousAt
  have hi := shell_integrable hg
  have hb : ball x.val r ⊆ shell n (3/4) (3/2) :=
    ball_subset_closedBall.trans (ball_in_shell x hr')
  rw [← ball_mass x.val hr,← shell_integral hg (by norm_num : (0:ℝ) < 3/4)
    (by norm_num : (3:ℝ)/4 < 3/2)]
  refine le_trans (b := ∫ y in ball x.val r, g (directionOf y)) ?_
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hb))
  apply setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hi.mono_set hb)
    measurableSet_ball
  intro y hy
  have hy' := ball_subset_closedBall hy
  have hl := (convex_closedBall x.val r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hs _ (ht hz)).differentiableAt (by simp))
    (fun z hz => hd _ (ht hz)) (mem_closedBall_self hr.le) hy'
  have he := (abs_norm_sub_norm_le (f y) (f x.val)).trans hl
  rw [abs_le,← dist_eq_norm] at he
  have hh : K * r ≤ ‖f y‖ := by
    linarith [he.1,mul_le_mul_of_nonneg_left (mem_closedBall.mp hy') hB]
  change (K*r)^2 ≤ (f (directionOf y).val)^2
  rw [← h y (ht hy'),← sq_abs (f y),← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (mul_nonneg hK hr.le) hh _

theorem power_rate (n : ℕ) (c t : ℝ) :
    Real.exp (-(c / ((n+3:ℕ):ℝ))*t) ^ (n+3) = Real.exp (-c*t) := by
  rw [← Real.exp_natCast_mul]
  congr 1
  field_simp

theorem uniform_decay
    (hb : ∃ B : ℝ, ∀ᶠ t in atTop, ∀ x ∈ tube n, ‖iteratedFDeriv ℝ 1 (u t) x‖ ≤ B)
    (hs : ∀ᶠ t in atTop, ∀ x ∈ tube n, ContDiffAt ℝ ∞ (u t) x)
    (hr : ∀ᶠ t in atTop, ∀ x ∈ tube n, u t x = u t (directionOf x).val)
    (he : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      (∫ y : Directions n, (u t y.val)^2 ∂area n) ≤ A * Real.exp (-c*t)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ x ∈ tube n, ‖u t x‖ ≤ A * Real.exp (-c*t) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨c,A,hc,hA,h⟩ := he
  let d := c / ((n+3:ℕ):ℝ)
  have hd : 0 < d := by unfold d; positivity
  let C := shellFactor n (3/4) (3/2)
  have hC : 0 < C := shellFactor_pos n (by norm_num) (by norm_num)
  let K := C * A / unitVolume n + 1
  have hv := unitVolume_pos n
  have hK : 0 < K := by unfold K; positivity
  have hK' : C * A < K^2 * unitVolume n := by
    rw [← div_lt_iff₀ hv]
    unfold K
    nlinarith [sq_nonneg (C * A / unitVolume n),div_pos (mul_pos hC hA) hv]
  refine ⟨d,|B| + K,hd,by positivity,?_⟩
  filter_upwards [hB,hs,hr,h,eventual_radius hd (by norm_num : (0:ℝ) < 1/8)]
    with t hb' hs' hr' h' hd' y hy
  rw [hr' _ hy]
  by_contra! hbad
  have hl := lower_mass (directionOf y) (Real.exp_pos _) hd' (abs_nonneg B) hK.le hs'
    (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (hb' z hz).trans (le_abs_self _))
    hr' hbad.le
  unfold d at hl
  rw [power_rate] at hl
  have hu := hl.trans (mul_le_mul_of_nonneg_left h' hC.le)
  rw [← mul_assoc] at hu
  exact (mul_lt_mul_of_pos_right hK' (Real.exp_pos (-c*t))).not_ge hu

end DecayInterpolation
end ChristoffelMinkowski.Spherical

