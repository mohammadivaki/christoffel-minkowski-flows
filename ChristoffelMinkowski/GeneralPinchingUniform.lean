module

public import ChristoffelMinkowski.GeneralPinchingPreserve

/-!
# A pinching constant determined by the initial curvatures and anisotropy

We choose the constant before fixing the speed, the multiplier or the time
interval. The function $Q$ is the spherical Hessian of $f$ plus $f$ times
the spherical metric, evaluated on the unit tangent bundle.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε δ : ℝ} {x : X} {i : Fin n}

variable [TopologicalSpace X] [CompactSpace X] [Nonempty X]

theorem uniform_pinching_nonneg {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
    {κ₀ : X → Fin n → ℝ} {Q : Y → ℝ} (hn : 0 < n)
    (hc₀ : Continuous fun p : X × Fin n => κ₀ p.1 p.2)
    (hp₀ : ∀ x j, 0 < κ₀ x j) (hQ : Continuous Q) (hQpos : ∀ y, 0 < Q y) :
    ∃ ε > 0, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {T : ℝ} {A : ℝ → X → Frame n},
      (∀ x, (A 0 x).κ = κ₀ x) →
      ContinuousOn (fun p : ℝ × X × Fin n => (A p.1 p.2.1).κ p.2.2)
        (Ico 0 T ×ˢ univ) →
      (∀ s ∈ Ioo 0 T, ∀ y, 0 < (A s y).H) →
      (∀ s ∈ Ioo 0 T, ∀ y, 0 ≤ (A s y).μ) →
      (∀ s ∈ Ioo 0 T, ∀ y j, (A s y).f + (A s y).q j ∈ Set.range Q) →
      EvolvesOn A T E → AndrewsInequality A T →
      ∀ t ∈ Ico 0 T, ∀ x i, ε * (A t x).H < (A t x).κ i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨m, M, hm, hM, hκ⟩ := positive_bounds hc₀ (fun p => hp₀ p.1 p.2)
  obtain ⟨a, b, ha, hb, hbounds⟩ := positive_bounds hQ hQpos
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨ε, hε, hlt⟩ := exists_between (lt_min (div_pos hm (mul_pos hM hn'))
    (div_pos ha (mul_pos hb hn')))
  have hsmall := (lt_div_iff₀ (mul_pos hb hn')).mp (lt_min_iff.mp hlt).2
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro E _ _ T A hinit hc hH hμ hf hev hand
  have hmean (s : ℝ) (hs : s ∈ Ico 0 T) (y : X) : 0 < (A s y).H := by
    rcases hs.1.eq_or_lt with he | hp
    · rw [← he, Frame.H, hinit]
      exact sum_pos (fun j _ => hp₀ y j) univ_nonempty
    · exact hH s ⟨hp, hs.2⟩ y
  have h₀ (x : X) (i : Fin n) : 0 < (A 0 x).S ε i := by
    apply sub_pos.mpr
    rw [Frame.H, hinit]
    have hsum : ∑ j, κ₀ x j ≤ M * n := by
      calc
        _ ≤ ∑ _ : Fin n, M := sum_le_sum fun j _ => (hκ (x, j)).2
        _ = M * n := by simp [mul_comm]
    exact (mul_le_mul_of_nonneg_left hsum hε.le).trans_lt
      (((lt_div_iff₀ (mul_pos hM hn')).mp (lt_min_iff.mp hlt).1).trans_le (hκ (x, i)).1)
  have hbound (s : ℝ) (hs : s ∈ Ioo 0 T) (y : X) (j : Fin n) :
      (A s y).f + (A s y).q j ∈ Icc a b := by
    obtain ⟨v, hv⟩ := hf s hs y j
    exact hv ▸ hbounds v
  intro t ht x i
  exact (mul_lt_mul_of_pos_right (half_lt_self hε) (hmean t ht x)).trans_le
    (preserve_pinching_nonneg hc hmean hμ hb hbound hev hand hε hsmall h₀ t ht x i)

end ChristoffelMinkowski.Pinching

