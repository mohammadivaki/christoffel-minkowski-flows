module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An integrable bound on the derivative of a curve

When the integral of the coefficient on the remaining time interval
is small, the maximum norm of the curve on a finite interval is
controlled by its initial value. We use this estimate for spatial
derivatives of the normal map and for differences of its values.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology

namespace ChristoffelMinkowski.LabelFlow

namespace Decay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {s t c A D : ℝ}

theorem vanish (hc : 0 < c) (A : ℝ) :
    Tendsto (fun r : ℝ => A * Real.exp (-c * r)) atTop (𝓝 0) := by
  simpa only [mul_zero,Function.comp_apply,id_eq] using (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))).const_mul A

theorem increment (hc : 0 < c) (ha : 0 ≤ A) (hst : s ≤ t)
    (hd : ∀ r ∈ Icc s t, HasDerivAt f (f' r) r)
    (hb : ∀ r ∈ Icc s t, ‖f' r‖ ≤ A * Real.exp (-c * r)) :
    ‖f t - f s‖ ≤ A / c * Real.exp (-c * s) := by
  let B := fun r => A / c * (Real.exp (-c * s) - Real.exp (-c * r))
  have hB (r : ℝ) : HasDerivAt B (A * Real.exp (-c * r)) r := by
    refine (((((hasDerivAt_id' r).const_mul (-c)).exp).const_sub
      (Real.exp (-c * s))).const_mul (A / c)).congr_deriv ?_
    field_simp
  have hh : ‖f t - f s‖ ≤ B t :=
    image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun r => f r - f s)
      (fun r hr => ((hd r hr).sub_const _).continuousAt.continuousWithinAt)
      (fun r hr => ((hd r ⟨hr.1,hr.2.le⟩).sub_const _).hasDerivWithinAt)
      (by simp [B]) hB (fun r hr => hb r ⟨hr.1,hr.2.le⟩) ⟨hst,le_rfl⟩
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
    (div_nonneg ha hc.le))

theorem growth (hc : 0 < c) (ha : 0 ≤ A) (hD : 0 ≤ D) (hst : s ≤ t)
    (hs : A / c * Real.exp (-c * s) ≤ 1 / 4)
    (hd : ∀ r ∈ Icc s t, HasDerivAt f (f' r) r)
    (hb : ∀ r ∈ Icc s t, ‖f' r‖ ≤ A * Real.exp (-c * r) * (D + ‖f r‖)) :
    ‖f t - f s‖ ≤ (D + ‖f s‖) / 2 := by
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hst)
    (show ContinuousOn (fun r => ‖f r‖) (Icc s t) from
      fun r hr => (hd r hr).continuousAt.norm.continuousWithinAt)
  have he (r : ℝ) (hr : r ∈ Icc s t) :
      ‖f r - f s‖ ≤ 1 / 4 * (D + ‖f u‖) := by
    have h₀ : 0 ≤ D + ‖f u‖ := add_nonneg hD (norm_nonneg _)
    have hsub : Icc s r ⊆ Icc s t := Icc_subset_Icc_right hr.2
    have h₁ (x) (hx : x ∈ Icc s r) :
        ‖f' x‖ ≤ A * (D + ‖f u‖) * Real.exp (-c * x) := by
      rw [mul_right_comm]
      exact (hb x (hsub hx)).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (hm (hsub hx)) _) (mul_nonneg ha (Real.exp_pos _).le))
    have h₂ := increment hc (mul_nonneg ha h₀) hr.1 (fun _ hx => hd _ (hsub hx)) h₁
    exact h₂.trans (by
      convert mul_le_mul_of_nonneg_right hs h₀ using 1
      ring)
  have hu' := norm_sub_norm_le (f u) (f s)
  linarith only [he u hu,he t ⟨hst,le_rfl⟩,hu',hD,norm_nonneg (f s)]

variable {ι : Type*} {S : Set ι} {X Y : ℝ → ι → E}

/-- A common time for the smallness estimate at all points. -/
theorem late_bound (hc : 0 < c) (ha : 0 ≤ A) (hD : 0 ≤ D)
    (hd : ∀ᶠ t in atTop, ∀ x ∈ S, HasDerivAt (fun r => X r x) (Y t x) t ∧
      ‖Y t x‖ ≤ A * Real.exp (-c * t) * (D + ‖X t x‖)) :
    ∃ s > 0, ∀ t ≥ s, ∀ x ∈ S, ‖X t x - X s x‖ ≤ (D + ‖X s x‖) / 2 := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (hd.and ((eventually_gt_atTop 0).and
    ((vanish hc (A/c)).eventually_le_const (show (0:ℝ) < 1 / 4 by norm_num))))
  exact ⟨s,(hs s le_rfl).2.1,fun t ht x hx =>
    growth hc ha hD ht (hs s le_rfl).2.2 (f := fun r => X r x) (f' := fun r => Y r x)
      (fun r hr => ((hs r hr.1).1 x hx).1) (fun r hr => ((hs r hr.1).1 x hx).2)⟩

/-- Uniform boundedness for the curve and exponential decay of its derivative. -/
theorem bounded (hc : 0 < c) (ha : 0 ≤ A) (hD : 0 ≤ D)
    (hd : ∀ᶠ t in atTop, ∀ x ∈ S, HasDerivAt (fun r => X r x) (Y t x) t ∧
      ‖Y t x‖ ≤ A * Real.exp (-c * t) * (D + ‖X t x‖))
    (hX : ∀ t > 0, ∃ M, ∀ x ∈ S, ‖X t x‖ ≤ M) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ t in atTop, ∀ x ∈ S, ‖X t x‖ ≤ B ∧ ‖Y t x‖ ≤ B * Real.exp (-c * t) := by
  obtain ⟨s,hs,h⟩ := late_bound hc ha hD hd
  obtain ⟨M,hM⟩ := hX s hs
  let L := D + 2 * |M|
  refine ⟨max L (A * (D + L)),le_max_of_le_left (by unfold L; positivity),?_⟩
  filter_upwards [hd,eventually_ge_atTop s] with t ht ht' x hx
  have hb : ‖X t x‖ ≤ L := by
    unfold L
    linarith only [h t ht' x hx,hM x hx,le_abs_self M,hD,abs_nonneg M,
      norm_sub_norm_le (X t x) (X s x)]
  refine ⟨le_max_of_le_left hb,(ht x hx).2.trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (le_max_of_le_right (mul_le_mul_of_nonneg_left (add_le_add_right hb D) ha))
    (Real.exp_pos _).le

theorem cauchy (hc : 0 < c) (ha : 0 ≤ A)
    (hd : ∀ᶠ t in atTop, ∀ x ∈ S, HasDerivAt (fun r => X r x) (Y t x) t ∧
      ‖Y t x‖ ≤ A * Real.exp (-c * t)) :
    UniformCauchySeqOn X atTop S := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨s,hs⟩ := eventually_atTop.mp (hd.and
    ((vanish hc (A/c)).eventually_lt_const hε))
  have he (r : ℝ) (hr : s ≤ r) (t : ℝ) (ht : r ≤ t) (x : ι) (hx : x ∈ S) :
      dist (X t x) (X r x) < ε := by
    rw [dist_eq_norm]
    exact (increment hc ha ht (f := fun r => X r x) (f' := fun r => Y r x)
      (fun z hz => ((hs z (hr.trans hz.1)).1 x hx).1)
      (fun z hz => ((hs z (hr.trans hz.1)).1 x hx).2)).trans_lt (hs r hr).2
  refine ⟨s,?_⟩
  intro r hr t ht x hx
  rcases le_total t r with h | h
  · exact he t ht r h x hx
  · rw [dist_comm]; exact he r hr t h x hx

omit [NormedSpace ℝ E] in
theorem uniform_limit [CompleteSpace E] (h : UniformCauchySeqOn X atTop S) :
    ∃ g, TendstoUniformlyOn X g atTop S := by
  have he (x) : ∃ v, x ∈ S → Tendsto (fun r => X r x) atTop (𝓝 v) := by
    by_cases hx : x ∈ S
    · obtain ⟨v,hv⟩ := cauchy_iff_exists_le_nhds.mp (h.cauchy_map hx)
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose g hg using he
  exact ⟨g,h.tendstoUniformlyOn_of_tendsto hg⟩

end Decay

end ChristoffelMinkowski.LabelFlow
