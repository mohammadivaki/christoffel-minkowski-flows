module

public import ChristoffelMinkowski.Supplement.Alternative
public import ChristoffelMinkowski.Variation

/-!
# The constant in (6.6)

The prescription can be multiplied by any positive number without changing
the velocity. When the prescription is fixed, the distinction between the
limit of the translated flow and the dilation solving (1.1) matters.
-/

public section
noncomputable section
namespace ChristoffelMinkowski

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] (ω : Measure X)
    {k : ℕ} {p φ : X → ℝ} {a : ℝ}

theorem multiplier_rescale_data (k : ℕ) (ha : 0 < a) (hφ : ∀ u, 0 < φ u) :
    multiplier ω k p (fun u => a * φ u) =
      multiplier ω k p φ / a ^ (-(1 : ℝ) / k) := by
  unfold multiplier
  simp_rw [fun u => Real.mul_rpow ha.le (hφ u).le (z := -(1 : ℝ) / k), mul_assoc]
  rw [integral_const_mul]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

theorem speed_rescale_data (k : ℕ) (ha : 0 < a) (hφ : ∀ u, 0 < φ u) :
    speed ω k p (fun u => a * φ u) = speed ω k p φ := by
  funext u
  unfold speed
  rw [multiplier_rescale_data ω k ha hφ, Real.mul_rpow ha.le (hφ u).le,
    ← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne']

variable [TopologicalSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)} {x : ℝ → E} {t : ℝ}

omit [CompactSpace X] in
theorem FlowAt.rescale_data (h : FlowAt ω k φ S P x t) (ha : 0 < a) (hφ : Positive φ) :
    FlowAt ω k (fun u => a * φ u) S P x t := by
  refine ⟨h.positive, ?_, h.scale, h.linearization⟩
  rw [speed_rescale_data ω k ha hφ.pos]
  exact h.motion

variable [Nonempty X] [OpensMeasurableSpace X] [IsFiniteMeasure ω] [ω.IsOpenPosMeasure]

theorem multiplier_at_stationary (hk : 0 < k) (hp : Positive p)
    (hφ : Positive φ) (h : rate ω k p φ = 0) {γ : ℝ} (hγ : 0 < γ)
    (he : ∀ u, p u = γ * φ u) :
    multiplier ω k p φ = γ ^ (-(1 : ℝ) / k) := by
  let u := Classical.arbitrary X
  have hs := (rate_eq_iff_stationary ω hk hp hφ).mp h u
  unfold speed at hs
  rw [sub_eq_zero, he, Real.mul_rpow hγ.le (hφ.pos u).le] at hs
  exact mul_right_cancel₀ (Real.rpow_pos_of_pos (hφ.pos u) _).ne' hs

end ChristoffelMinkowski
