module

public import ChristoffelMinkowski.WeakLimit
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Optional variants of the approximation in Section 7

ChristoffelMinkowski.Approximation follows the proof in Section 7 under
the hypotheses stated there.
Here we construct the translations only near τ = 1 by minimizing the energy
on a small closed ball. The local argument is independent of the two entropy
point theorems cited in the paper. For even data and an antipodally invariant
measure we prove that the translation vanishes for every τ in [0,1).
-/

public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.Homotopy

private lemma cont_integral_potential {X U : Type*} [MetricSpace X] [ProperSpace X]
    [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U] [OpensMeasurableSpace U]
    (μ : Measure U) [IsFiniteMeasure μ] {g : X → U → ℝ} {x : X}
    (k : ℕ) (hg : Continuous g.uncurry) (hp : ∀ u, 0 < g x u) :
    ContinuousAt (fun y => ∫ u, potential k (g y u) ∂μ) x := by
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.eventually_iff.mp (pos_near hg hp)
  let f := fun (y : closedBall x r) (u : U) => potential k (g y u)
  have hc : Continuous f.uncurry := by
    refine continuous_potential (g := fun w : (closedBall x r) × U => g w.1.val w.2) k ?_ (fun w => h w.1.prop w.2)
    exact hg.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
  have := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  apply ContinuousWithinAt.continuousAt _ (closedBall_mem_nhds x hr)
  apply ContinuousOn.continuousWithinAt _ (mem_closedBall_self hr.le)
  rw [continuousOn_iff_continuous_domRestrict]
  have hI := continuous_parametric_integral_of_continuous (μ := μ) hc isCompact_univ
  simp only [setIntegral_univ] at hI
  exact hI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (sphere (0 : E) 1)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h : sphere (0 : E) 1 → ℝ} {z : E} {k : ℕ}

theorem energy_strict (hk : 0 < k) (hh : Continuous h) (hp : ∀ u, 0 < h u)
    (hm : moment μ k h 0 = 0) (hn : z ≠ 0) (hz : ∀ u, 0 < gap h z u) :
    energy μ k h 0 < energy μ k h z := by
  let f := fun t : ℝ => energy μ k h (0 + t • z)
  let d := fun t : ℝ => ⟪z, moment μ k h (0 + t • z)⟫
  have H (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (u) : 0 < gap h (0 + t • z) u := by
    simp only [gap, zero_add, real_inner_smul_left]
    have hu := hz u
    unfold gap at hu
    rcases ht.1.eq_or_lt with h0 | h0
    · simpa [← h0] using hp u
    · exact sub_pos.mpr ((mul_lt_mul_of_pos_left (sub_pos.mp hu) h0).trans_le
        (mul_le_of_le_one_left (hp u).le ht.2))
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (d t) t :=
    hasDerivAt_energy μ hk hh z (H t ht)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hz₀ : ∀ u, 0 < gap h 0 u := by simpa [gap] using hp
  have hpos : 0 < d c := by
    have := moment_strict μ hk hh hn hc.1 hz₀ (H c (Ioo_subset_Icc_self hc))
    rwa [hm, inner_zero_right] at this
  rw [he] at hpos
  simpa [f, sub_pos] using hpos

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_gap (hh : Continuous h) :
    Continuous (fun w : (ℝ × E) × sphere (0 : E) 1 =>
      gap (interpolate h w.1.1) w.1.2 w.2) := by
  unfold gap interpolate
  fun_prop

omit [μ.IsOpenPosMeasure] in
private lemma continuousAt_energy (hh : Continuous h) {p : ℝ × E}
    (hp : ∀ u, 0 < gap (interpolate h p.1) p.2 u) (k : ℕ) :
    ContinuousAt (fun q : ℝ × E => energy μ k (interpolate h q.1) q.2) p :=
  cont_integral_potential μ (g := fun q : ℝ × E => gap (interpolate h q.1) q.2)
    k (continuous_gap hh) hp

/-- For every sufficiently small perturbation of the parameter, the energy has
an interior minimum in a prescribed neighborhood of the origin. -/
theorem exists_small_translation (hk : 0 < k) (hh : Continuous h) (hp : ∀ u, 0 < h u)
    (hm : moment μ k h 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝 (1 : ℝ), ∃ z : E, ‖z‖ < ε ∧
      (∀ u, 0 < gap (interpolate h τ) z u) ∧ moment μ k (interpolate h τ) z = 0 := by
  let G := fun p : ℝ × E => gap (interpolate h p.1) p.2
  have hc : Continuous G.uncurry := continuous_gap hh
  have hp₀ : ∀ u, 0 < G (1, 0) u := by simpa [G, gap] using hp
  obtain ⟨δ, hδ, hD⟩ := nhds_basis_closedBall.eventually_iff.mp (pos_near hc hp₀)
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ hε)
  have hadm {τ : ℝ} (hτ : τ ∈ closedBall (1 : ℝ) δ) {y : E} (hy : y ∈ closedBall (0 : E) r) :
      ∀ u, 0 < G (τ, y) u := by
    apply hD
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le (mem_closedBall.mp hτ) ((mem_closedBall.mp hy).trans (lt_min_iff.mp hr').1.le)
  let J := fun q : ℝ × E => energy μ k (interpolate h q.1) q.2
  have hbd : ∀ᶠ τ in 𝓝 (1 : ℝ), ∀ y ∈ sphere (0 : E) r, J (τ, 0) < J (τ, y) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro y hy
    have hc₀ : ContinuousAt J (1, 0) := continuousAt_energy μ hh hp₀ k
    have hpy := hadm (mem_closedBall_self hδ.le) (sphere_subset_closedBall hy)
    have hcy : ContinuousAt J (1, y) := continuousAt_energy μ hh hpy k
    have hne : y ≠ 0 := by
      intro he
      simp [he, hr.ne] at hy
    have H : J (1, 0) < J (1, y) := by
      simp only [J, interpolate_one]
      exact energy_strict μ hk hh hp hm hne (by simpa only [G, interpolate_one] using hpy)
    exact (hc₀.comp_of_eq (f := fun q : ℝ × E => (q.1, (0 : E))) (x := (1, y))
      (continuousAt_fst.prodMk_nhds continuousAt_const) rfl).eventually_lt hcy H
  filter_upwards [hbd, closedBall_mem_nhds (1 : ℝ) hδ] with τ hb hτ
  have hcont : ContinuousOn (energy μ k (interpolate h τ)) (closedBall (0 : E) r) := by
    intro y hy
    have H : ContinuousAt J (τ, y) := continuousAt_energy μ hh (hadm hτ hy) k
    exact (H.comp (f := fun x => (τ, x))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hm₀ := mem_closedBall_self (x := (0 : E)) hr.le
  obtain ⟨y, hy, hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_, hm₀⟩ hcont
  have hiy : y ∈ ball (0 : E) r := by
    rw [mem_ball]
    exact (mem_closedBall.mp hy).lt_of_ne (fun he => (hb y (mem_sphere.mpr he)).not_ge
      (hmin hm₀))
  have hi : Continuous (interpolate h τ) := continuous_const.add (continuous_const.mul hh)
  refine ⟨y, ?_, hadm hτ hy, moment_eq_zero_of_isLocalMin μ hk hi (hadm hτ hy)
    (hmin.isLocalMin (closedBall_mem_nhds_of_mem hiy))⟩
  simpa only [dist_zero_right] using (mem_ball.mp hiy).trans (lt_min_iff.mp hr').2

/-- The translations are uniquely determined near τ = 1. -/
theorem exists_translation (hk : 0 < k) (hh : Continuous h) (hp : ∀ u, 0 < h u)
    (hm : moment μ k h 0 = 0) :
    ∃ z : ℝ → E, Tendsto z (𝓝 1) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝 (1 : ℝ), (∀ u, 0 < gap (interpolate h τ) (z τ) u) ∧
        moment μ k (interpolate h τ) (z τ) = 0 := by
  classical
  obtain ⟨V, hV, hchoice⟩ := eventually_iff_exists_mem.mp
    (exists_small_translation μ hk hh hp hm zero_lt_one)
  let z := fun τ => if ht : τ ∈ V then (hchoice τ ht).choose else 0
  have he : ∀ᶠ τ in 𝓝 (1 : ℝ), (∀ u, 0 < gap (interpolate h τ) (z τ) u) ∧
      moment μ k (interpolate h τ) (z τ) = 0 := by
    filter_upwards [hV] with τ hτ
    simpa only [z, dite_eq_left hτ] using (hchoice τ hτ).choose_spec.2
  refine ⟨z, Metric.tendsto_nhds.mpr ?_, he⟩
  intro ε hε
  filter_upwards [he, exists_small_translation μ hk hh hp hm hε] with τ ht ha
  obtain ⟨y, hy, hpy, hmy⟩ := ha
  have hi : Continuous (interpolate h τ) := continuous_const.add (continuous_const.mul hh)
  rw [dist_zero_right, moment_unique μ hk hi ht.1 hpy ht.2 hmy]
  exact hy

omit [MeasurableSpace E] [BorelSpace E] in
theorem uniform_convergence (k : ℕ) (hh : Continuous h) (hp : ∀ u, 0 < h u)
    {z : ℝ → E} (hz : Tendsto z (𝓝 1) (𝓝 0)) :
    TendstoUniformly (fun τ => density k (interpolate h τ) (z τ))
      (density k h 0) (𝓝 1) := by
  let G := fun p : ℝ × E => gap (interpolate h p.1) p.2
  let D := fun p : ℝ × E => density k (interpolate h p.1) p.2
  have hc : Continuous G.uncurry := continuous_gap hh
  have hp₀ : ∀ u, 0 < G (1, 0) u := by simpa [G, gap] using hp
  have hU := pos_near hc hp₀
  have hu : TendstoUniformly D (D (1, 0)) (𝓝 (1, 0)) := by
    apply ContinuousOn.tendstoUniformly (U := {p | ∀ u, 0 < G p u}) hU
    exact (hc.continuousOn.pow k).inv₀ (fun p hp' => (pow_pos (hp'.1 p.2) k).ne')
  have ht : Tendsto (fun τ => (τ, z τ)) (𝓝 1) (𝓝 (1, 0)) := tendsto_id.prodMk_nhds hz
  rw [Metric.tendstoUniformly_iff] at hu ⊢
  intro ε hε
  simpa only [D, interpolate_one] using ht.eventually (hu ε hε)

/-- Lemma 7.1 near τ = 1. The hypotheses on the data are the vanishing
first moment and the weak inequality for the support Hessian. The construction
only needs a finite Borel measure positive on nonempty open sets. -/
theorem approximation (hk : 0 < k) {φ : sphere (0 : E) 1 → ℝ}
    (hc : Continuous φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u, φ u • (u : E) ∂μ) = 0)
    (hweak : ∀ (u v : sphere (0 : E) 1) (ho : ⟪(u : E), (v : E)⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (fun x => φ x ^ (-(1 : ℝ) / k)) r) :
    let f := fun x => φ x ^ (-(1 : ℝ) / k)
    ∃ z : ℝ → E, Tendsto z (𝓝 1) (𝓝 0) ∧
      TendstoUniformly (fun τ => density k (interpolate f τ) (z τ)) φ (𝓝 1) ∧
      ∀ᶠ τ in 𝓝[<] (1 : ℝ),
        (∀ x, 0 < gap (interpolate f τ) (z τ) x) ∧
        (∀ x, 0 < density k (interpolate f τ) (z τ) x) ∧
        moment μ k (interpolate f τ) (z τ) = 0 ∧
        ∀ (u v : sphere (0 : E) 1) (ho : ⟪(u : E), (v : E)⟫ = 0),
          ∃ R > 0, HasRadius u v ho
            (fun x => density k (interpolate f τ) (z τ) x ^ (-(1 : ℝ) / k)) R := by
  intro f
  have hf : Continuous f := hc.rpow_const (fun x => Or.inl (hp x).ne')
  have hf' : ∀ x, 0 < f x := fun x => Real.rpow_pos_of_pos (hp x) _
  have he : density k f 0 = φ := by
    funext x
    simp only [density, gap, inner_zero_left, sub_zero, f]
    exact density_root hk (hp x)
  have hm' : moment μ k f 0 = 0 := by rwa [moment, he]
  obtain ⟨z, hz, hτ⟩ := exists_translation μ hk hf hf' hm'
  have hu := uniform_convergence k hf hf' hz
  rw [he] at hu
  refine ⟨z, hz, hu, ?_⟩
  have ht : ∀ᶠ τ in 𝓝[<] (1 : ℝ), τ ∈ Ico (0 : ℝ) 1 :=
    (eventually_ge_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin
  filter_upwards [ht, hτ.filter_mono nhdsWithin_le_nhds] with τ ha hb
  refine ⟨hb.1, fun x => inv_pos.mpr (pow_pos (hb.1 x) k), hb.2, ?_⟩
  intro u v ho
  obtain ⟨r, hr, hR⟩ := hweak u v ho
  exact strict_radius u v ho hk ha hb.1 hR hr

/-- Antipodal map on the unit sphere. -/
@[expose] def antipode (x : sphere (0 : E) 1) : sphere (0 : E) 1 :=
  ⟨-x.val, by simp [norm_eq_of_mem_sphere x]⟩

/-- For even data and an antipodally invariant measure, the origin is the
unique admissible translation with vanishing first moment for every τ < 1. -/
theorem even_translation (hk : 0 < k) {τ : ℝ} (ht : τ ∈ Ico (0 : ℝ) 1)
    (hμ : μ.map antipode = μ) (hh : Continuous h) (hp : ∀ x, 0 < h x)
    (he : ∀ x, h (antipode x) = h x) :
    (∀ x, 0 < gap (interpolate h τ) 0 x) ∧
    ∀ z, (∀ x, 0 < gap (interpolate h τ) z x) →
      (moment μ k (interpolate h τ) z = 0 ↔ z = 0) := by
  have hi : Continuous (interpolate h τ) := continuous_const.add (continuous_const.mul hh)
  have hg (x) : 0 < gap (interpolate h τ) 0 x := by
    rw [gap, inner_zero_left, sub_zero, interpolate]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (mul_nonneg ht.1 (hp x).le)
  let F := fun x => density k (interpolate h τ) 0 x • x.val
  have hc : Continuous F := (continuous_density hi hg).smul continuous_subtypeVal
  have ha : Continuous (antipode (E := E)) := continuous_subtypeVal.neg.subtype_mk _
  have HF (x) : F (antipode x) = -F x := by
    simp only [F, density, gap, interpolate, he, inner_zero_left, sub_zero]
    exact smul_neg _ _
  have hm : moment μ k (interpolate h τ) 0 = 0 := by
    have H := integral_map (μ := μ) ha.measurable.aemeasurable hc.aestronglyMeasurable
    simp only [hμ, HF, integral_neg] at H
    have h2 : (2 : ℝ) • (∫ x, F x ∂μ) = 0 := by
      rw [two_smul, add_eq_zero_iff_eq_neg]
      exact H
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  refine ⟨hg, fun z hz => ⟨fun hzm => moment_unique μ hk hi hz hg hzm hm, ?_⟩⟩
  rintro rfl
  exact hm

end ChristoffelMinkowski.Homotopy

namespace ChristoffelMinkowski.WeakLimit

open Homotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n k : ℕ}
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Sphere E)) {φ : E → ℝ}
variable [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- A sequence of smooth strict data satisfying the moment condition, converging
with all derivatives to the data of Corollary 1.2. -/
theorem approximate_weak_data (hk : 0 < k)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hm : (∫ u, φ u.val • u.val ∂μ) = 0)
    (hweak : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r) :
    ∃ ψ : ℕ → E → ℝ, (∀ j, StrictData μ k (ψ j)) ∧ SmoothLimit ψ φ := by
  have hc' : Continuous (fun x : Sphere E => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨z, hz, _, hτ⟩ := approximation μ hk hc' hp hm hweak
  let G := fun τ => extension k φ (τ, z τ)
  have he : ∀ᶠ τ in 𝓝[<] (1 : ℝ), StrictData μ k (G τ) := by
    filter_upwards [hτ] with τ ha
    refine ⟨?_, ha.2.1, ha.2.2.1, ha.2.2.2⟩
    intro x
    have H := smooth_extension (k := k) (p := (τ, z τ)) (hc x) (hp x) (ha.1 x)
    exact H.comp (f := fun y => ((τ, z τ), y)) x.val (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨a, ha⟩ := exists_seq_tendsto (𝓝[<] (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ha.eventually he)
  refine ⟨fun j => G (a (j + N)), fun j => hN _ (Nat.le_add_left _ _), ?_⟩
  have ht : Tendsto (fun j => a (j + N)) atTop (𝓝 (1 : ℝ)) :=
    (ha.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  intro m
  have H := smooth_convergence (φ := φ) hk (fun x hx => hc ⟨x, hx⟩)
    (fun x hx => hp ⟨x, hx⟩) hz m
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε hε
  exact ht.eventually (H ε hε)

/-- A separate proof of Corollary 1.2 via the local construction of translations,
conditional on strict solvability, precompactness, and constant rank. -/
theorem local_corollary (hk : 0 < k) (hkn : k < n)
    (hdim : Module.finrank ℝ E = n + 1)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Sphere E, 0 < φ u.val)
    (hm : (∫ u, φ u.val • u.val ∂μ) = 0)
    (hweak : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r)
    (hex : StrictExistence μ n k) (hcomp : Precompact μ n k φ)
    (hrank : Module.finrank ℝ E = n + 1 → k < n → FullRank n k φ) :
    ∃ S : Support E n, S.Strict ∧ S.Solves k φ := by
  obtain ⟨ψ, hs, hlim⟩ := approximate_weak_data μ hk hc hp hm hweak
  exact solve_limit μ hex hcomp (hrank hdim hkn) hs hlim

end ChristoffelMinkowski.WeakLimit

namespace ChristoffelMinkowski.WeakLimit.Support
open Homotopy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} (S : Support E n)

/-- An independent observation about a support at its minimum. -/
theorem radius_at_minimum {u : Sphere E} (hm : ∀ v : Sphere E, S.s u.val ≤ S.s v.val)
    (i : Fin n) : S.s u.val ≤ S.radii u i := by
  obtain ⟨e, he⟩ := S.principal u
  let v : Sphere E := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val, v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have ht : tangent u v ho = e i := rfl
  have hR : HasRadius u v ho (fun x => S.s x.val) (S.radii u i) := by
    simpa only [ht, e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he v ho
  obtain ⟨d, hd, hdd⟩ := hR
  have h0 : circle u v ho 0 = u := by
    apply Subtype.ext
    simp [circle]
  apply sub_nonneg.mp
  apply second_nonneg _ hd hdd
  intro t
  rw [h0]
  exact hm _

/-- A positive minimum forces full rank at one point. -/
theorem strict_of_constant_rank [FiniteDimensional ℝ E]
    (hs : ∀ u i, 0 ≤ S.radii u i) (hr : ∀ u v, S.rank u = S.rank v) : S.Strict := by
  intro u i
  have hc : Continuous (fun x : Sphere E => S.s x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (S.smooth x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨w, _, hm⟩ := isCompact_univ.exists_isMinOn ⟨u, mem_univ _⟩ hc.continuousOn
  have hfull : S.rank w = (Finset.univ : Finset (Fin n)).card :=
    Finset.card_filter_eq_iff.mpr fun j _ =>
      ((S.positive w).trans_le (S.radius_at_minimum (fun v => hm (mem_univ v)) j)).ne'
  have hu := (hr u w).trans hfull
  exact (hs u i).lt_of_ne (Ne.symm (Finset.card_filter_eq_iff.mp hu i (Finset.mem_univ _)))

end ChristoffelMinkowski.WeakLimit.Support
