module

public import ChristoffelMinkowski.LabelLimitTransport

/-!
# Uniform convergence of the spatial derivatives of the flow

The exponential rate may depend on the order of differentiation. For
each fixed order we use the minimum of the finitely many rates needed
for the composition estimate.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow

namespace Decay

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : ℝ → E → F} {V : ℝ → F → F}
    {K : Set E} {t : ℝ} {x : E}

structure Orbit (X : ℝ → E → F) (V : ℝ → F → F) (K : Set E) : Prop where
  compact : IsCompact K
  smooth : ∀ t > 0, ∀ x ∈ K, ContDiffAt ℝ ∞ X.uncurry (t,x)
  field : ∀ t > 0, ∀ x ∈ K, ContDiffAt ℝ ∞ (V t) (X t x)
  equation : ∀ t > 0, ∀ x ∈ K, ∀ᶠ z in 𝓝 x,
    HasDerivAt (fun r => X r z) (V t (X t z)) t
  velocity : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
    ∀ x ∈ K, ‖iteratedFDeriv ℝ j (V t) (X t x)‖ ≤ A * Real.exp (-c * t)

theorem Orbit.spatial (h : Orbit X V K) (ht : 0 < t) (hx : x ∈ K) :
    ContDiffAt ℝ ∞ (X t) x :=
  (h.smooth t ht x hx).comp (f := fun z => (t,z)) x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem Orbit.at_time (h : Orbit X V K) (m : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ B, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (X t) x‖ ≤ B :=
  h.compact.exists_bound_of_continuousOn (fun _ hx =>
    ((h.spatial ht hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)

theorem Orbit.rate (h : Orbit X V K) (ht : 0 < t) (hx : x ∈ K) (m : ℕ) :
    HasDerivAt (fun r => iteratedFDeriv ℝ m (X r) x)
      (iteratedFDeriv ℝ m (V t ∘ X t) x) t :=
  derivative_jet_of_rate (h.smooth t ht x hx) (h.equation t ht x hx) m

theorem weaken {c d A B : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ A) (hab : A ≤ B) (hd : d ≤ c) :
    A * Real.exp (-c * t) ≤ B * Real.exp (-d * t) :=
  mul_le_mul hab (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hd) ht))
    (Real.exp_pos _).le (ha.trans hab)

theorem Orbit.coefficients (h : Orbit X V K) (m : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ x ∈ K, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (V t) (X t x)‖ ≤ A * Real.exp (-c * t) := by
  induction m with
  | zero =>
    obtain ⟨c,A,hc,ha,hb⟩ := h.velocity 0
    refine ⟨c,A,hc,ha,?_⟩
    filter_upwards [hb] with t ht x hx j hj
    exact (Nat.eq_zero_of_le_zero hj).symm ▸ ht x hx
  | succ m ih =>
    obtain ⟨c,A,hc,ha,hb⟩ := ih
    obtain ⟨d,B,hd,hB,hb'⟩ := h.velocity (m+1)
    refine ⟨min c d,max A B,lt_min hc hd,lt_max_of_lt_left ha,?_⟩
    filter_upwards [hb,hb',eventually_ge_atTop 0] with t ht ht' ht₀ x hx j hj
    rcases hj.eq_or_lt with rfl | hj'
    · exact (ht' x hx).trans (weaken ht₀ hB.le (le_max_right _ _) (min_le_right _ _))
    exact (ht x hx j (Nat.le_of_lt_succ hj')).trans
      (weaken ht₀ ha.le (le_max_left _ _) (min_le_left _ _))

theorem Orbit.composed (h : Orbit X V K) (m : ℕ)
    (ih : ∃ B, 1 ≤ B ∧ ∀ᶠ t in atTop, ∀ x ∈ K, ∀ j < m, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ B) :
    ∃ c A D : ℝ, 0 < c ∧ 0 ≤ A ∧ 0 ≤ D ∧ ∀ᶠ t in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (V t ∘ X t) x‖ ≤ A * Real.exp (-c * t) *
        (D + ‖iteratedFDeriv ℝ m (X t) x‖) := by
  obtain ⟨B,hB,hB'⟩ := ih
  obtain ⟨c,A,hc,ha,hb⟩ := h.coefficients m
  refine ⟨c,m.factorial * A,B ^ m,hc,by positivity,by positivity,?_⟩
  filter_upwards [hb,hB',eventually_gt_atTop 0] with t ht ht' ht₀ x hx
  rw [mul_assoc (m.factorial:ℝ) A]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [norm_iteratedFDeriv_zero,Function.comp_apply,Nat.factorial_zero,
      Nat.cast_one,one_mul,pow_zero]
    have hu := ht x hx 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at hu
    exact hu.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (norm_nonneg _)))
  exact composed_bound hm (h.field _ ht₀ _ hx) (h.spatial ht₀ hx) hB (ht x hx) (ht' x hx)


theorem Orbit.control (h : Orbit X V K) (m : ℕ) :
    (∃ B, 1 ≤ B ∧ ∀ᶠ t in atTop, ∀ x ∈ K, ∀ j ≤ m, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ B) ∧
    UniformCauchySeqOn (fun t => iteratedFDeriv ℝ m (X t)) atTop K := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hl : ∃ B, 1 ≤ B ∧ ∀ᶠ t in atTop, ∀ x ∈ K, ∀ j < m, ‖iteratedFDeriv ℝ j (X t) x‖ ≤ B := by
      cases m with
      | zero => exact ⟨1,le_rfl,Eventually.of_forall fun _ _ _ _ hj => (Nat.not_lt_zero _ hj).elim⟩
      | succ m => simpa only [Nat.lt_succ_iff] using (ih m (Nat.lt_succ_self _)).1
    obtain ⟨c,A,D,hc,ha,hD,hb⟩ := h.composed m hl
    obtain ⟨L,hL,hb'⟩ := hl
    obtain ⟨B,hB,hb''⟩ := bounded (X := fun t => iteratedFDeriv ℝ m (X t))
      (Y := fun t => iteratedFDeriv ℝ m (V t ∘ X t)) hc ha hD
      (by
        filter_upwards [hb,eventually_gt_atTop 0] with t ht ht' x hx
        exact ⟨h.rate ht' hx m,ht _ hx⟩) (h.at_time m)
    refine ⟨⟨max L B,hL.trans (le_max_left _ _),?_⟩,
      cauchy (Y := fun t => iteratedFDeriv ℝ m (V t ∘ X t)) hc hB ?_⟩
    · filter_upwards [hb',hb''] with t ht ht' x hx j hj
      rcases hj.eq_or_lt with rfl | hj'
      · exact le_max_of_le_right (ht' _ hx).1
      exact le_max_of_le_left (ht _ hx j hj')
    filter_upwards [hb'',eventually_gt_atTop 0] with t ht ht' x hx
    exact ⟨h.rate ht' hx m,(ht _ hx).2⟩

end Decay

end ChristoffelMinkowski.LabelFlow
