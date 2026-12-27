module

public import ChristoffelMinkowski.Centroid
public import ChristoffelMinkowski.SupportBody
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The centroid in the limit in Section 6

Uniform convergence of the supports implies convergence of the indicators
away from the boundary. The boundary of a convex body has measure zero.
We apply dominated convergence to the volume and the first moment.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Spherical
open Approximation
variable {n : ℕ}

theorem body_translate {s h : Directions n → ℝ} {c : Ambient n}
    (he : ∀ u, h u = s u - ⟪c, u.val⟫) :
    body h = (fun x => x - c) '' body s := by
  ext x
  constructor
  · intro hx
    refine ⟨x + c, fun u => ?_, add_sub_cancel_right _ _⟩
    rw [inner_add_left]
    exact le_sub_iff_add_le.mp ((hx u).trans_eq (he u))
  · rintro ⟨y, hy, rfl⟩ u
    rw [inner_sub_left, he]
    exact sub_le_sub (hy u) le_rfl

theorem mem_body_stable (s : C(Directions n, ℝ)) {x : Ambient n}
    (hx : x ∉ frontier (body s)) :
    ∀ᶠ h : C(Directions n, ℝ) in 𝓝 s, x ∈ body h ↔ x ∈ body s := by
  by_cases hx' : x ∈ body s
  · have hi : x ∈ interior (body s) := by
      by_contra hn
      exact hx ⟨subset_closure hx', hn⟩
    have hu : ∀ᶠ h : C(Directions n, ℝ) in 𝓝 s,
        ∀ u ∈ (univ : Set (Directions n)), ⟪x, u.val⟫ < h u := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro u _
      have h₁ : Continuous (fun p : C(Directions n, ℝ) × Directions n => ⟪x, p.2.val⟫) :=
        continuous_const.inner (continuous_subtypeVal.comp continuous_snd)
      have h₂ : Continuous (fun p : C(Directions n, ℝ) × Directions n => p.1 p.2) :=
        continuous_eval
      exact h₁.continuousAt.eventually_lt h₂.continuousAt
        (sub_pos.mp ((mem_interior_iff s.continuous).mp hi u))
    exact hu.mono fun h hh => iff_of_true (fun u => (hh u (mem_univ _)).le) hx'
  · change ¬∀ u : Directions n, ⟪x, u.val⟫ ≤ s u at hx'
    obtain ⟨u, hu⟩ := not_forall.mp hx'
    have h₁ : Continuous (fun h : C(Directions n, ℝ) => h u) :=
      (ContinuousMap.evalCLM ℝ u).continuous
    filter_upwards [h₁.continuousAt.eventually_lt continuousAt_const (not_le.mp hu)] with h hh
    exact iff_of_false (fun hmem => hh.not_ge (hmem u)) (fun hmem => hu (hmem u))

theorem continuous_body_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Ambient n → V) (hf : Continuous f) :
    Continuous (fun h : C(Directions n, ℝ) => ∫ x in body h, f x ∂volume) := by
  have he (h : C(Directions n, ℝ)) :
      (∫ x in body h, f x ∂volume) = ∫ x, (body h).indicator f x ∂volume :=
    (integral_indicator (compact_body h.continuous).measurableSet).symm
  simp_rw [he]
  apply continuous_iff_continuousAt.mpr
  intro s
  let K := body (fun u => s u + 1)
  have hc : IsCompact K := compact_body (s.continuous.add continuous_const)
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖K.indicator f x‖)
  · exact Eventually.of_forall fun h =>
      (hf.aestronglyMeasurable.indicator (compact_body h.continuous).measurableSet)
  · filter_upwards [Metric.ball_mem_nhds s zero_lt_one] with h hh
    apply Eventually.of_forall
    intro x
    by_cases hm : x ∈ body h
    · have hK : x ∈ K := by
        intro u
        have hdist : dist (h u) (s u) < 1 :=
          (ContinuousMap.dist_apply_le_dist _).trans_lt hh
        rw [Real.dist_eq] at hdist
        exact (hm u).trans (by linarith [(abs_lt.mp hdist).2])
      rw [indicator_of_mem hm, indicator_of_mem hK]
    · rw [indicator_of_notMem hm, norm_zero]
      exact norm_nonneg _
  · exact ((hf.continuousOn.integrableOn_compact hc).integrable_indicator hc.measurableSet).norm
  · have ha : ∀ᵐ x ∂volume, x ∉ frontier (body s) := by
      simpa only [ae_iff, not_not, ofPred_mem_eq] using (convex_body s).addHaar_frontier volume
    filter_upwards [ha] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [mem_body_stable s hx] with h hh
    by_cases hm : x ∈ body s
    · rw [indicator_of_mem hm, indicator_of_mem (hh.mpr hm)]
    · rw [indicator_of_notMem hm, indicator_of_notMem (mt hh.mp hm)]

theorem continuousAt_centroid (s : C(Directions n, ℝ)) (hi : (interior (body s)).Nonempty) :
    ContinuousAt (fun h : C(Directions n, ℝ) => centroid (body h)) s := by
  have hv : Continuous (fun h : C(Directions n, ℝ) => volume.real (body h)) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using
      continuous_body_integral (fun _ : Ambient n => (1 : ℝ)) continuous_const
  have hp : 0 < volume.real (body s) :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
      (measure_mono interior_subset)).ne' (compact_body s.continuous).measure_lt_top.ne
  exact (hv.continuousAt.inv₀ hp.ne').smul
    (continuous_body_integral (fun x : Ambient n => x) continuous_id).continuousAt

end ChristoffelMinkowski.Spherical
