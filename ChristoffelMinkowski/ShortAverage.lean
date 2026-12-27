module

public import ChristoffelMinkowski.NewtonCodazzi
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Ring

/-!
# Radial averaging for the initial value problem

The weight and its derivative vanish at both ends of the interval.
Thus the average of the radial second derivative can be estimated
in terms of the function alone.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

def weight (r : ℝ) := 30 * (r-1)^2 * (2-r)^2
def first (r : ℝ) := 60 * (r-1) * (2-r) * (3-2*r)
def second (r : ℝ) := 60 * (6*r^2 - 18*r + 13)

theorem weight_rate (r : ℝ) : HasDerivAt weight (first r) r := by
  have h := ((((hasDerivAt_id' r).sub_const 1).pow 2).const_mul 30).mul
    (((hasDerivAt_id' r).const_sub 2).pow 2)
  exact h.congr_deriv (by simp only [first,Pi.pow_apply]; ring)

theorem first_rate (r : ℝ) : HasDerivAt first (second r) r := by
  have h := ((((hasDerivAt_id' r).sub_const 1).const_mul 60).mul
    ((hasDerivAt_id' r).const_sub 2)).mul (((hasDerivAt_id' r).const_mul 2).const_sub 3)
  exact h.congr_deriv (by simp only [second,Pi.mul_apply]; ring)

theorem weight_cont : Continuous weight := continuous_iff_continuousAt.mpr fun r =>
  (weight_rate r).continuousAt

theorem first_cont : Continuous first := continuous_iff_continuousAt.mpr fun r =>
  (first_rate r).continuousAt

theorem second_cont : Continuous second := by unfold second; fun_prop

theorem weight_mass : (∫ r in (1:ℝ)..2, weight r) = 1 := by
  let G := fun r : ℝ => 6 * (r-1)^5 - 15 * (r-1)^4 + 10 * (r-1)^3
  have h (r : ℝ) : HasDerivAt G (weight r) r := by
    have d := (hasDerivAt_id' r).sub_const 1
    exact ((((d.pow 5).const_mul 6).sub ((d.pow 4).const_mul 15)).add
      ((d.pow 3).const_mul 10)).congr_deriv (by unfold weight; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    (weight_cont.intervalIntegrable _ _)]
  norm_num [G]

theorem weight_radial {v a b : ℝ → ℝ} (hv : ∀ r, HasDerivAt v (a r) r)
    (ha : ∀ r, HasDerivAt a (b r) r) (hb : Continuous b) :
    (∫ r in (1:ℝ)..2, weight r * b r) = ∫ r in (1:ℝ)..2, second r * v r := by
  have hc : Continuous a := continuous_iff_continuousAt.mpr fun r => (ha r).continuousAt
  have hd : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    weight_cont.continuousOn hc.continuousOn (fun r _ => weight_rate r) (fun r _ => ha r)
    (first_cont.intervalIntegrable _ _) (hb.intervalIntegrable _ _),
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      first_cont.continuousOn hd.continuousOn (fun r _ => first_rate r) (fun r _ => hv r)
      (second_cont.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  norm_num [weight,first]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def average (χ : ℝ → ℝ) (v : E → F) (x : E) := ∫ r in (1:ℝ)..2, χ r • v (r • x)

theorem average_fderiv {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {v : E → F} (hv : ContDiff ℝ 1 v) :
    fderiv ℝ (average χ v) = average (fun r => χ r * r) (fderiv ℝ v) := by
  let g := fun x : E => fun r : ℝ => χ r • v (r • x)
  have hc : ContDiff ℝ 1 g.uncurry :=
    (hχ.comp contDiff_snd).smul (hv.comp (contDiff_snd.smul contDiff_fst))
  ext x y
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := 1) (b := 2) (f := g) (x₀ := x) (univ_mem) hc.contDiffOn
  have hr (r : ℝ) : fderiv ℝ (fun w => g w r) x = (χ r * r) • fderiv ℝ v (r • x) := by
    have h := (((hv.differentiable one_ne_zero (r • x)).hasFDerivAt.comp
      (f := fun w => r • w) x ((hasFDerivAt_id x).const_smul r)).const_smul (χ r))
    apply h.fderiv.trans
    ext z
    simp [mul_smul]
  change fderiv ℝ (fun w => ∫ r in (1:ℝ)..2, g w r) x y = _
  simp only [hd.fderiv,hr,average]

theorem average_radial {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    (∫ r in (1:ℝ)..2, weight r * fderiv ℝ (fderiv ℝ v) (r • x) x x) =
      average second v x := by
  have h₁ := hv.fderiv_right (m := 1) (by decide)
  apply weight_radial (v := fun r => v (r • x)) (a := fun r => fderiv ℝ v (r • x) x)
  · intro r
    have hx : HasDerivAt (fun s : ℝ => s • x) x r := by
      simpa using (hasDerivAt_id' r).smul_const x
    exact ((hv.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt r hx)
  · intro r
    have hx : HasDerivAt (fun s : ℝ => s • x) x r := by
      simpa using (hasDerivAt_id' r).smul_const x
    have h := ((h₁.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r hx).clm_apply
      (hasDerivAt_const r x)
    exact h.congr_deriv (by simp)
  · have hc := (h₁.fderiv_right (m := 0) (by decide)).continuous
    exact ((hc.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).clm_apply continuous_const

end ChristoffelMinkowski.Short
