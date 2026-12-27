module

public import ChristoffelMinkowski.Supplement.Alternative
public import ChristoffelMinkowski.Sphere

/-!
# Supplementary checks of the scale in (6.6)
-/

public section
open MeasureTheory

namespace ChristoffelMinkowski
variable {n k : ℕ} {X : Type*} [MeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]
    [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [NeZero ω]
    {r : X → Fin n → ℝ} {φ : X → ℝ}

section Stationarity

variable [Nonempty X] [ω.IsOpenPosMeasure]

omit [NeZero ω] in
/-- At a stationary state, dilation of every radius by μ solves (1.1). -/
theorem stationary_iff_pk_scaled (hk : 0 < k) (hkn : k ≤ n) (hc : Continuous r)
    (hr : ∀ x i, 0 < r x i) (hφ : Positive φ) :
    (∀ x, speed ω k (fun y => pk k (r y)) φ x = 0) ↔
      ∀ x, pk k (fun i => multiplier ω k (fun y => pk k (r y)) φ * r x i) = φ x := by
  have hp := positive_pk hkn hc hr
  rw [← rate_eq_iff_stationary ω hk hp hφ, (rate_nonpos_and_eq ω hk hp hφ).2]
  simp only [pk_scale]

omit [NeZero ω] in
/-- For constant data every radius is stationary in (1.4).
The prescribed equation (1.1) singles out the radius in `existsUnique_radius`. -/
theorem round_stationary (hk : 0 < k) (hkn : k ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ x, speed ω k (fun _ => pk k (fun _ : Fin n => a)) (fun _ => b) x = 0 := by
  have hp : Positive (fun _ : X => pk k (fun _ : Fin n => a)) :=
    ⟨continuous_const, fun _ => pk_pos hkn (fun _ => ha)⟩
  have hb' : Positive (fun _ : X => b) := ⟨continuous_const, fun _ => hb⟩
  rw [← rate_eq_iff_stationary ω hk hp hb', rate_eq_iff_proportional ω hk hp hb']
  exact ⟨_, div_pos (pk_pos hkn (fun _ => ha)) hb,
    fun _ => (div_mul_cancel₀ _ hb.ne').symm⟩

omit [NeZero ω] in
/-- In dimension two with k = 1, unit radii and unit data, the speed vanishes
while the unnormalized first symmetric polynomial equals two. -/
theorem round_stationary_example :
    (∀ x, speed ω 1 (fun _ => pk 1 (fun _ : Fin 2 => 1)) (fun _ => 1) x = 0) ∧
      pk 1 (fun _ : Fin 2 => 1) = 2 := by
  refine ⟨round_stationary ω (by decide) (by decide) zero_lt_one zero_lt_one, ?_⟩
  norm_num [pk_const]

end Stationarity

end ChristoffelMinkowski

namespace ChristoffelMinkowski.Spherical

/-- On the unit sphere in three-space p₁ = 2. For unit data the speed
vanishes, yet the undilated sphere does not solve (1.1). -/
theorem round_scale_example :
    Prescribed 1 (fun _ : Directions 2 => 1) (fun _ => 2) ∧
    (∀ u, speed (area 2) 1 (fun _ => 2) (fun _ => 1) u = 0) ∧
    ¬ Prescribed 1 (fun _ : Directions 2 => 1) (fun _ => 1) ∧
    Prescribed 1 (fun _ : Directions 2 => 1 / 2) (fun _ => 1) := by
  have : Nonempty (Directions 2) := directions_nonempty _
  obtain ⟨hs, he⟩ := round_stationary_example (area 2)
  rw [he] at hs
  refine ⟨(round_equation_iff zero_lt_one).mpr (by norm_num), hs, ?_,
    (round_equation_iff (by norm_num)).mpr (by norm_num)⟩
  intro h
  have hu := (round_equation_iff zero_lt_one).mp h (Classical.arbitrary (Directions 2))
  norm_num at hu

end ChristoffelMinkowski.Spherical
