module

public import ChristoffelMinkowski.Lieberman

/-!
# A uniform choice of the time intervals in Lemma 6.4
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Continuation
open Spherical LowerSpeed

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {W₀ : Slice n}

theorem upper_speed (hk : 0 < k) (hkn : k ≤ n) (H : Theory k φ W₀) (h₀ : W 0 = W₀)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ U > 0, ∀ t : ℝ, 0 ≤ t → ∀ y, speedF k W t y ≤ U := by
  have g := H.geometry 1 zero_lt_one W h₀ (fun t ht => hw t ht.1)
  have hc : ContinuousOn (fun y => speedF k W 0 y) univ :=
    g.continuous.comp (f := fun x : Directions n => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨⟨le_rfl, zero_lt_one⟩, mem_univ x⟩)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc
  have hi (y : Directions n) : speedF k W 0 y ≤ B :=
    (le_abs_self _).trans (hB y (mem_univ _))
  let P := H.P
  let c := P.δ ^ 2 * P.ε
  let C := P.quadratic n k
  let U := max (max (B / P.δ) (C / c)) (max (1 / (P.duration / 2)) ((C + 1) / c)) * P.D
  refine ⟨max 1 U, zero_lt_one.trans_le (le_max_left _ _), fun t ht y => ?_⟩
  have hs : SolvesOn k φ W 0 (t + 1) := fun r hr => hw r hr.1
  have G := H.geometry _ (by linarith : 0 < t + 1) W h₀ hs
  exact (G.upper_bound hs hk hkn hi t ⟨ht, lt_add_one _⟩ y).trans (le_max_right _ _)

/-- The constants in the two local estimates depend on the previously
established bounds. The choice of center can vary between intervals. -/
def LocalEstimates (k : ℕ) (P : Bounds) (W : ℝ → Slice n) : Prop :=
  ∀ U > 0, (∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ U) →
    ∃ Q : Parameters, Q.U = U ∧ 2 * Q.ℓ ≤ P.duration ∧
      Q.K = (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ ∧ Q.B = P.M * P.H ∧
      ∀ s : ℝ, 0 ≤ s → ∀ z, (∀ t ∈ Ico s (s + 2 * Q.ℓ),
        closedBall z (2 * P.δ) ⊆ body (W t)) →
        ∃ G : Graph W z (Ico s (s + 2 * Q.ℓ)), Nonempty (Lieberman k P Q G s)

theorem local_harnack (hk : 0 < k) (hkn : k ≤ n) (H : Theory k φ W₀) (h₀ : W 0 = W₀)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hlocal : LocalEstimates k H.P W) :
    LocalHarnack k W := by
  obtain ⟨U, hU, hu⟩ := upper_speed hk hkn H h₀ hw
  obtain ⟨Q, hq, hℓ, hK, hB, h⟩ := hlocal U hU hu
  refine ⟨Q, fun s hs => ?_⟩
  have ht := add_pos_of_nonneg_of_pos hs (mul_pos zero_lt_two Q.length_pos)
  have he : SolvesOn k φ W 0 (s + 2 * Q.ℓ) := fun r hr => hw r hr.1
  obtain ⟨z, hz⟩ := (H.geometry _ ht W h₀ he).interior_center he hk hkn
    ⟨hs, lt_add_of_pos_right _ (mul_pos zero_lt_two Q.length_pos)⟩
  rw [min_eq_right (add_le_add_right hℓ s)] at hz
  obtain ⟨G, ⟨R⟩⟩ := h s hs z hz
  exact R.chart hk hkn hw hs Subset.rfl (hq.symm ▸ hu) hK hB

end ChristoffelMinkowski.Continuation
