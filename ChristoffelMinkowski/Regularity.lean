module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The equations in Lemmas 6.1 and 6.2

In a radial chart, V(s) denotes v(t, ξ + sτeₗ). The shape operator in the
argument of F varies on the segment joining the two endpoint values.
The regularity theorems used after these calculations are external inputs.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Regularity

open MeasureTheory Set intervalIntegral

/-- Equation (6.2). The entries C, D and N denote the contracted difference
of the connections, the raised derivative of f and the components of ν.
The hypotheses express the time and space changes of coordinates and (2.1). -/
theorem round_equation {n : ℕ} (C D N grad : Fin n → ℝ)
    {F μ f d₁ d₂ material partialTime induced round : ℝ}
    (ht : material = partialTime + ∑ j, (μ * f - F) * N j * grad j)
    (hx : induced = round + ∑ j, C j * grad j)
    (he : material = induced - (∑ j, μ * D j * grad j) + d₁ * F + d₂) :
    -partialTime + round + (∑ j, (C j - μ * D j - (μ * f - F) * N j) * grad j)
      + d₁ * F + d₂ = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib] at *
  linarith

/-- At fixed time (6.1) is the elliptic equation (6.3). -/
theorem elliptic_equation {ρt μ f F v : ℝ} (hv : 0 < v) (he : ρt = (μ * f - F) * v) :
    F = μ * f - ρt / v := by
  rw [he, mul_div_cancel_right₀ _ hv.ne']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {a b : E} {V dV : ℝ → ℝ} {L : ℝ → E →L[ℝ] ℝ} {τ : ℝ}

def segment (a b : E) (s : ℝ) : E := a + s • (b - a)

def coefficient (V : ℝ → ℝ) (L : ℝ → E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  ∫ s in (0 : ℝ)..1, V s • L s

theorem coefficient_apply (hV : ContinuousOn V (uIcc 0 1)) (hL : ContinuousOn L (uIcc 0 1))
    (x : E) :
    coefficient V L x = ∫ s in (0 : ℝ)..1, V s * L s x := by
  exact ((ContinuousLinearMap.apply ℝ ℝ x).intervalIntegral_comp_comm
    (μ := volume) (hV.smul hL).intervalIntegrable).symm

/-- Lower and upper bounds on a test direction pass to the averaged coefficient. -/
theorem coefficient_bounds (hV : ContinuousOn V (uIcc 0 1)) (hL : ContinuousOn L (uIcc 0 1))
    {x : E} {m M : ℝ} (hb : ∀ s ∈ Icc (0 : ℝ) 1, V s * L s x ∈ Icc m M) :
    coefficient V L x ∈ Icc m M := by
  rw [coefficient_apply hV hL]
  have hi : IntervalIntegrable (fun s => V s * L s x) volume 0 1 :=
    (hV.mul (hL.clm_apply continuousOn_const)).intervalIntegrable
  constructor
  · simpa using integral_mono_on zero_le_one (intervalIntegrable_const (c := m)) hi
      (fun s hs => (hb s hs).1)
  · simpa using integral_mono_on zero_le_one hi (intervalIntegrable_const (c := M))
      (fun s hs => (hb s hs).2)

structure SegmentData (F : E → ℝ) (a b : E) (V dV : ℝ → ℝ)
    (L : ℝ → E →L[ℝ] ℝ) (τ : ℝ) : Prop where
  velocity : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt V (τ * dV s) s
  derivative : ∀ s ∈ uIcc (0 : ℝ) 1, HasFDerivAt F (L s) (segment a b s)
  continuous_dV : ContinuousOn dV (uIcc 0 1)
  continuous_L : ContinuousOn L (uIcc 0 1)

theorem SegmentData.deriv (h : SegmentData F a b V dV L τ) (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
    HasDerivAt (fun r => F (segment a b r)) (L s (b - a)) s := by
  have ha : HasDerivAt (segment a b) (b - a) s := by
    unfold segment
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (b - a)).const_add a
  exact (h.derivative s hs).comp_hasDerivAt s ha

/-- The two integrals in the calculation on page 2388. -/
theorem SegmentData.quotient (h : SegmentData F a b V dV L τ) (hτ : τ ≠ 0) :
    (V 1 * F b - V 0 * F a) / τ =
      (∫ s in (0 : ℝ)..1, dV s * F (segment a b s)) +
      coefficient V L (τ⁻¹ • (b - a)) := by
  have hv : ContinuousOn V (uIcc 0 1) := fun s hs =>
    (h.velocity s hs).continuousAt.continuousWithinAt
  have hf : ContinuousOn (fun s => F (segment a b s)) (uIcc (0 : ℝ) 1) :=
    fun s hs => (h.deriv s hs).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun s => τ * (dV s * F (segment a b s))) volume 0 1 :=
    (continuousOn_const.mul (h.continuous_dV.mul hf)).intervalIntegrable
  have hj : IntervalIntegrable (fun s => V s * L s (b - a)) volume 0 1 :=
    (hv.mul (h.continuous_L.clm_apply continuousOn_const)).intervalIntegrable
  have he := integral_eq_sub_of_hasDerivAt (f := fun s => V s * F (segment a b s))
    (fun s hs => ((h.velocity s hs).mul (h.deriv s hs)).congr_deriv
      (show τ * dV s * F (segment a b s) + V s * L s (b - a) =
        τ * (dV s * F (segment a b s)) + V s * L s (b - a) by ring)) (hi.add hj)
  rw [integral_add hi hj, intervalIntegral.integral_const_mul, ← coefficient_apply hv h.continuous_L] at he
  have ha : segment a b 0 = a := by simp [segment]
  have hb : segment a b 1 = b := by simp [segment]
  rw [ha, hb] at he
  rw [← he, map_smul, smul_eq_mul]
  field_simp

/-- Subtract (6.1) at the two points in the chart. The decomposition of the
difference of the shape operators uses the radial graph formula in [Ger06a].
Here H is the contraction of the Hessian of the difference quotient with
the inverse metric divided by vρ². The other terms are collected in R. -/
theorem difference_equation (h : SegmentData F a b V dV L τ) (hτ : τ ≠ 0)
    {ρ₀ ρ₁ : ℝ → ℝ} {t μ f₀ f₁ : ℝ} {H R : E}
    (h₀ : HasDerivAt ρ₀ ((μ * f₀ - F a) * V 0) t)
    (h₁ : HasDerivAt ρ₁ ((μ * f₁ - F b) * V 1) t)
    (hA : τ⁻¹ • (b - a) = R - H) :
    HasDerivAt (fun r => (ρ₁ r - ρ₀ r) / τ)
      (coefficient V L H + (μ * ((f₁ * V 1 - f₀ * V 0) / τ) -
        (∫ s in (0 : ℝ)..1, dV s * F (segment a b s)) - coefficient V L R)) t := by
  have he := h.quotient hτ
  rw [hA, map_sub] at he
  apply ((h₁.sub h₀).div_const τ).congr_deriv
  linear_combination -he

end ChristoffelMinkowski.Regularity
