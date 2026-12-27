module

public import ChristoffelMinkowski.Convergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Decay of the integral and its time derivative

Use the integrating factor exp(t/C). For the derivative, compare
with a mean slope on an interval of length exp(−t/(2C)).
-/

@[expose] public section
noncomputable section

open Set Filter Topology
namespace ChristoffelMinkowski.Spherical.Stability

variable {e d v : ℝ → ℝ} {C M L : ℝ}

theorem exp_bound (hC : 0 < C)
    (hd : ∀ t > 0, HasDerivAt e (d t) t) (hn : ∀ t > 0, 0 ≤ e t)
    (he : ∀ t > 0, e t ≤ C * -d t) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ t ≥ 1, e t ≤ A * (Real.exp (-c*t))^2 := by
  let c := (2*C)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let E := fun t => e t * Real.exp (C⁻¹*t)
  let D := fun t => d t * Real.exp (C⁻¹*t) + e t * (Real.exp (C⁻¹*t) * C⁻¹)
  have hD (t) (ht : 0 < t) : HasDerivAt E (D t) t := by
    have h : HasDerivAt (fun r => C⁻¹*r) C⁻¹ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul C⁻¹
    exact (hd t ht).mul h.exp
  have hanti : AntitoneOn E (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Ioi _)
      (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hD r (interior_subset hr)).hasDerivWithinAt) ?_
    intro r hr
    have h : e r * C⁻¹ ≤ -d r := by
      rw [← div_eq_mul_inv,div_le_iff₀ hC,mul_comm]
      exact he r (interior_subset hr)
    unfold D
    linarith only [mul_le_mul_of_nonneg_right h (Real.exp_pos (C⁻¹*r)).le]
  have h₁ : 0 ≤ E 1 := mul_nonneg (hn 1 zero_lt_one) (Real.exp_pos _).le
  refine ⟨c,E 1 + 1,hc,by positivity,fun t ht => ?_⟩
  have hh : E t ≤ E 1 + 1 :=
    (hanti (show (1:ℝ) ∈ Ioi 0 from zero_lt_one)
      (show t ∈ Ioi 0 from zero_lt_one.trans_le ht) ht).trans (le_add_of_nonneg_right zero_le_one)
  have hi : Real.exp (-c*t)^2 = (Real.exp (C⁻¹*t))⁻¹ := by
    rw [pow_two,← Real.exp_add,← Real.exp_neg]
    congr 1
    unfold c
    field_simp
    ring
  rw [hi,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  exact hh

theorem exp_speed (hC : 0 < C) (hM : 0 < M) (hL : 0 < L)
    (hd : ∀ t > 0, HasDerivAt e (d t) t) (hn : ∀ t > 0, 0 ≤ e t)
    (he : ∀ t > 0, e t ≤ C * -d t) (hv : ∀ t > 0, v t ≤ M * -d t)
    (hl : ∀ t > 0, ∀ r > 0, |d t - d r| ≤ L * |t-r|) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, v t ≤ A * Real.exp (-c*t) := by
  obtain ⟨c,A,hc,hA,h⟩ := exp_bound hC hd hn he
  refine ⟨c,M * (A+L),hc,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht' := zero_lt_one.trans_le ht
  let δ := Real.exp (-c*t)
  have hδ : 0 < δ := Real.exp_pos _
  obtain ⟨r,hr,hq⟩ := exists_hasDerivAt_eq_slope e d (lt_add_of_pos_right t hδ)
    (fun s hs => (hd s (ht'.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => hd s (ht'.trans hs.1))
  have hs : -d r ≤ A * δ := by
    rw [hq,add_sub_cancel_left,← neg_div,div_le_iff₀ hδ]
    have h₀ : e t ≤ A * δ^2 := h t ht
    linarith only [h₀,hn _ (add_pos ht' hδ)]
  have h₁ := hl r (ht'.trans hr.1) t ht'
  rw [abs_of_pos (sub_pos.mpr hr.1)] at h₁
  have h₂ : d r - d t ≤ L * δ :=
    ((le_abs_self _).trans h₁).trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hL.le)
  refine (hv t ht').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (show -d t ≤ (A+L)*δ by linarith only [hs,h₂]) hM.le

end ChristoffelMinkowski.Spherical.Stability
