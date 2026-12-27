module

public import ChristoffelMinkowski.DecayInterpolationMass
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponential decay of all spatial derivatives

At each order take a difference quotient on a smaller ball. The
first-order Taylor remainder is bounded in terms of the uniform bound
two derivatives higher. A step size equal to the square root of the
decay factor balances the two terms.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Spherical

open Continuation

namespace DecayInterpolation

variable {n : ℕ} {r c A B K : ℝ}

theorem derivative_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {f : E → F}
    (hr : 0 < r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs : ∀ y ∈ closedBall x r, ContDiffAt ℝ ∞ f y)
    (hf : ∀ y ∈ closedBall x r, ‖f y‖ ≤ A * r^2)
    (hd : ∀ y ∈ closedBall x r, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) :
    ‖fderiv ℝ f x‖ ≤ (2*A+B) * r := by
  have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
  have hl (y) (hy : y ∈ closedBall x r) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ B*r := by
    have hh := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((hs z hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
      hd hx hy
    rw [← dist_eq_norm y x] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hB)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  let y := x + r • v
  have hy : y - x = r • v := add_sub_cancel_left x _
  have hn : ‖y - x‖ = r := by rw [hy,norm_smul,Real.norm_of_nonneg hr.le,hv,mul_one]
  have hm : y ∈ closedBall x r := mem_closedBall.mpr ((dist_eq_norm _ _).trans hn).le
  have he := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hs z hz).differentiableAt (by simp)) hl hx hm
  rw [hn,hy,map_smul] at he
  have hp := (norm_sub_le (f y) (f x)).trans (add_le_add (hf _ hm) (hf _ hx))
  have hh := (abs_norm_sub_norm_le (f y - f x) (r • fderiv ℝ f x v)).trans he
  rw [norm_smul,Real.norm_of_nonneg hr.le,abs_le] at hh
  apply le_of_mul_le_mul_left _ hr
  linarith [hh.1]

def OnBalls {F : Type} [NormedAddCommGroup F] (v : ℝ → Ambient n → F) (R : ℝ) :=
  ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ x : Directions n, ∀ y ∈ closedBall x.val R,
    ‖v t y‖ ≤ A * Real.exp (-c*t)

theorem first_decay {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ → Ambient n → F} (hr : 0 < r) (hr' : r ≤ 1/8)
    (hb : ∃ B : ℝ, ∀ᶠ t in atTop, ∀ x ∈ tube n, ‖iteratedFDeriv ℝ 2 (v t) x‖ ≤ B)
    (hs : ∀ᶠ t in atTop, ∀ x ∈ tube n, ContDiffAt ℝ ∞ (v t) x)
    (he : OnBalls v r) : OnBalls (fun t => fderiv ℝ (v t)) (r/2) := by
  obtain ⟨B,hB⟩ := hb
  obtain ⟨c,A,hc,hA,h⟩ := he
  refine ⟨c/2,2*A+|B|,half_pos hc,by positivity,?_⟩
  filter_upwards [hB,hs,h,eventual_radius (half_pos hc) (half_pos hr)]
    with t hb' hs' h' hd x y hy
  let d := Real.exp (-(c/2)*t)
  have he' : d^2 = Real.exp (-c*t) := by
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have hm : closedBall y d ⊆ closedBall x.val r :=
    closedBall_subset_closedBall' (by linarith [mem_closedBall.mp hy,show d ≤ r/2 from hd])
  have ht := hm.trans (ball_in_tube x hr')
  apply derivative_bound (Real.exp_pos _) hA.le (abs_nonneg B)
    (fun z hz => hs' z (ht hz))
  · intro z hz
    exact (h' x z (hm hz)).trans_eq (congrArg (A * ·) he'.symm)
  · intro z hz
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact (hb' z (ht hz)).trans (le_abs_self B)

theorem jet_decay (n j : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {v : ℝ → Ambient n → F} {r : ℝ}, 0 < r → r ≤ 1/8 →
      (∀ m : ℕ, ∃ B : ℝ, ∀ᶠ t in atTop, ∀ x ∈ tube n,
        ‖iteratedFDeriv ℝ m (v t) x‖ ≤ B) →
      (∀ᶠ t in atTop, ∀ x ∈ tube n, ContDiffAt ℝ ∞ (v t) x) →
      OnBalls v r →
      ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ x : Directions n,
        ‖iteratedFDeriv ℝ j (v t) x.val‖ ≤ A * Real.exp (-c*t) := by
  induction j with
  | zero =>
    intro F _ _ v r hr _ _ _ he
    obtain ⟨c,A,hc,hA,h⟩ := he
    refine ⟨c,A,hc,hA,?_⟩
    filter_upwards [h] with t ht x
    rw [norm_iteratedFDeriv_zero]
    exact ht x _ (mem_closedBall_self hr.le)
  | succ j ih =>
    intro F _ _ v r hr hr' hb hs he
    have hh := first_decay hr hr' (hb 2) hs he
    have hb' (m : ℕ) : ∃ B : ℝ, ∀ᶠ t in atTop, ∀ x ∈ tube n,
        ‖iteratedFDeriv ℝ m (fderiv ℝ (v t)) x‖ ≤ B := by
      obtain ⟨B,hB⟩ := hb (m+1)
      refine ⟨B,?_⟩
      filter_upwards [hB] with t ht x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact ht x hx
    have hs' : ∀ᶠ t in atTop, ∀ x ∈ tube n, ContDiffAt ℝ ∞ (fderiv ℝ (v t)) x := by
      filter_upwards [hs] with t ht x hx
      exact (ht x hx).fderiv_right (by simp)
    obtain ⟨c,A,hc,hA,h⟩ := ih (half_pos hr) ((half_lt_self hr).le.trans hr') hb' hs' hh
    refine ⟨c,A,hc,hA,?_⟩
    filter_upwards [h] with t ht x
    rw [← norm_iteratedFDeriv_fderiv]
    exact ht x

end DecayInterpolation

/-- Uniform higher derivative bounds and exponential decay of the integral
of the square imply exponential decay at every order on the sphere. -/
theorem decay_interpolation {n : ℕ} {u : ℝ → Ambient n → ℝ}
    (hb : ∀ j : ℕ, ∃ A : ℝ, ∀ᶠ t in atTop, ∀ x ∈ Continuation.tube n,
      ‖iteratedFDeriv ℝ j (u t) x‖ ≤ A)
    (hs : ∀ᶠ t in atTop, ∀ x ∈ Continuation.tube n, ContDiffAt ℝ ∞ (u t) x)
    (hr : ∀ᶠ t in atTop, ∀ x ∈ Continuation.tube n, u t x = u t (directionOf x).val)
    (he : ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      (∫ y : Directions n, (u t y.val)^2 ∂area n) ≤ A * Real.exp (-c*t))
    (j : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ x : Directions n,
      ‖iteratedFDeriv ℝ j (u t) x.val‖ ≤ A * Real.exp (-c*t) := by
  obtain ⟨c,A,hc,hA,h⟩ := DecayInterpolation.uniform_decay (hb 1) hs hr he
  apply DecayInterpolation.jet_decay n j (r := 1/8) (by norm_num) le_rfl hb hs
  refine ⟨c,A,hc,hA,?_⟩
  filter_upwards [h] with t ht x y hy
  exact ht y (DecayInterpolation.ball_in_tube x le_rfl hy)

end ChristoffelMinkowski.Spherical

