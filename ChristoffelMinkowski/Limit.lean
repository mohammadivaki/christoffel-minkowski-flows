module

public import ChristoffelMinkowski.Centered
public import ChristoffelMinkowski.Convergence

/-!
# The limit in (6.6)

For the centered states, compactness replaces the higher regularity estimates.
Injectivity of P on this set is the uniqueness input from convex geometry.
The map Q can be the quotient by the linear functions on the sphere.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski
open MeasureTheory Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty X]
    {ω : Measure X} [IsFiniteMeasure ω] [ω.IsOpenPosMeasure]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)}
    {φ : X → ℝ} {k : ℕ} {x z : ℝ → E} {K : Set E}

/-- At a stationary point the scale is the quotient in (6.6). -/
theorem stationary_scale {p s : X → ℝ} (hk : 0 < k) (hφ : Positive φ) (hp : Positive p)
    (hs : Positive s) (h : rate ω k p φ = 0) :
    0 < pairing ω s p / pairing ω s φ ∧
    ∀ u, p u = (pairing ω s p / pairing ω s φ) * φ u := by
  obtain ⟨γ, hγ, he⟩ := (Andrews.rate_and_equality ω hk hp hφ).2.mp h
  have hq : pairing ω s p / pairing ω s φ = γ := by
    conv_lhs => lhs; rw [funext he, pairing_scale]
    exact mul_div_cancel_right₀ _ ((hs.mul hφ).integral_pos ω).ne'
  rw [hq]
  exact ⟨hγ, he⟩

omit [MeasurableSpace X] [OpensMeasurableSpace X] [Nonempty X] [CompactSpace X] in
/-- Homogeneity converts (6.6) to (1.1) by a single dilation. -/
theorem normalize_density {y : E} {γ : ℝ} (hk : 0 < k) (hγ : 0 < γ)
    (hscale : ∀ a : ℝ, 0 < a → P (a • y) = a ^ k • P y)
    (he : ∀ u, P y u = γ * φ u) :
    ∀ u, P (γ ^ (-(1 : ℝ) / k) • y) u = φ u := by
  intro u
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [hscale _ (Real.rpow_pos_of_pos hγ _), ← Real.rpow_mul_natCast hγ.le,
    div_mul_cancel₀ _ hk', Real.rpow_neg_one]
  change γ⁻¹ * P y u = _
  rw [he, inv_mul_cancel_left₀ hγ.ne']

/-- In a compact family of centered states, all stationary limits at one
energy level agree if the area density determines a centered state uniquely. -/
theorem convergence_of_compact_flow {Y : Type*} [UniformSpace Y] [T2Space Y]
    (hk : 0 < k) (hφ : Positive φ) (h : TranslatedFlow ω k φ S P x z)
    (hK : IsCompact K) (hz : ∀ t : ℝ, 0 ≤ t → z t ∈ K)
    (hc : ContinuousOn P K) (hp : ∀ y ∈ K, Positive (P y))
    (hs : ∀ y ∈ K, Positive (S y)) (huniq : InjOn P K)
    (Q : C(X, ℝ) → Y) (hQ : UniformContinuous Q) (hsep : InjOn (Q ∘ S) K)
    (htranslate : ∀ t : ℝ, 0 ≤ t → Q (S (z t)) = Q (S (x t))) :
    ∃ y ∈ K, Tendsto z atTop (𝓝 y) ∧
      pairing ω (S y) (P y) = pairing ω (S (x 0)) (P (x 0)) ∧
      ∀ u, P y u = (pairing ω (S (x 0)) (P (x 0)) / pairing ω (S y) φ) * φ u := by
  let A (y : E) := pairing ω (S y) (P y)
  let B (y : E) := pairing ω (S y) φ
  let D (y : E) := rate ω k (P y) φ
  let K' := K ∩ A ⁻¹' {A (x 0)}
  have hA : ContinuousOn A K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_pairing ω (S.continuous.comp continuous_subtypeVal) hc.domRestrict
  have hsub : K' ⊆ K := inter_subset_left
  have hK' : IsCompact K' := hK.of_isClosed_subset
    (hA.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton) hsub
  have hz' (r : ℝ) (hr : 0 ≤ r) : z r ∈ K' :=
    ⟨hz r hr, h.mixed_constant hk hφ hr⟩
  have hB : Continuous B := continuous_pairing ω S.continuous
    (continuous_const (y := (⟨φ, hφ.cont⟩ : C(X, ℝ))))
  have hD : ContinuousOn D K := continuous_rate_on ω k hc hp hφ
  have hsupport := h.uniform_support hφ hK hz hc hp
  have hu : UniformContinuousOn (fun r => Q (S (z r))) (Ici 0) :=
    (hQ.comp_uniformContinuousOn hsupport).congr fun t ht => (htranslate t ht).symm
  have hd := uniformContinuousOn_observable hK hz hD
    (hQ.continuous.comp S.continuous).continuousOn hsep hu
  have hn (r : ℝ) (hr : 0 < r) : D (z r) ≤ 0 :=
    (Andrews.rate_and_equality ω hk (hp _ (hz r hr.le)) hφ).1
  have he (y : E) (hy : y ∈ K') (heq : D y = 0) (u : X) :
      P y u = A (x 0) / B y * φ u := by
    have H := (stationary_scale hk hφ (hp _ hy.1) (hs _ hy.1) heq).2 u
    change P y u = A y / B y * φ u at H
    exact (show A y = A (x 0) from hy.2) ▸ H
  have hi (y : E) (hy : y ∈ K') (w : E) (hw : w ∈ K')
      (hdy : D y = 0) (hdw : D w = 0) (hb : B y = B w) : y = w := by
    apply huniq hy.1 hw.1
    ext u
    rw [he y hy hdy u, he w hw hdw u, hb]
  obtain ⟨y, hy, heq, ht⟩ := tendsto_stationary_of_unique hK' hz' hB.continuousOn
    (hD.mono hsub) hd (fun _ hr => h.energy_deriv hφ hr) hn hi
  exact ⟨y, hy.1, ht, hy.2, he y hy heq⟩

end ChristoffelMinkowski
