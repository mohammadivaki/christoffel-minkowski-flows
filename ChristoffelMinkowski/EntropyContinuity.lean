module

public import ChristoffelMinkowski.Approximation

/-!
# Continuity of the entropy point in Lemma 7.1

We prove the specialization of Ivaki [Iva16, Theorem 7.1, pp. 2150–2151]
used in Section 7. Hausdorff convergence confines the minimizing points
to a neighborhood of the limiting body. As in the proof of that theorem,
we exclude all limiting points other than the unique minimizer. To handle
a possible boundary point q, we test the first variation at the midpoint
of q and the limiting entropy point. The gap there is strictly positive,
so the argument also applies to the logarithmic entropy. The same test,
together with the bound in Lemma 7.1, proves continuity on the full
parameter interval.
-/

public section
noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Approximation

open Homotopy WeakLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure (Sphere E)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {h : Sphere E → ℝ} {k : ℕ} {x : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma positive_segment {y : E} (hx : ∀ u, 0 < gap h x u)
    (hy : y ∈ body h) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∀ u, 0 < gap h (x + t • (y - x)) u := by
  intro u
  rw [gap, inner_add_left, real_inner_smul_left, inner_sub_left]
  have hu := sub_pos.mp (hx u)
  have he := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hu)
  linarith [mul_le_mul_of_nonneg_left (hy u) ht.1]

/-- The vanishing moment characterizes a global minimizer in the interior. -/
theorem entropyPoint_of_moment (hk : 0 < k) (hc : Continuous h)
    (hx : ∀ u, 0 < gap h x u) (hm : moment μ k h x = 0) : EntropyPoint μ k h x := by
  refine ⟨(mem_interior_iff hc).mpr hx, ?_⟩
  intro y hy
  by_cases he : y = x
  · exact he ▸ le_rfl
  let f := fun t : ℝ => energy μ k h (x + t • (y - x))
  let d := fun t : ℝ => ⟪y - x, moment μ k h (x + t • (y - x))⟫
  have H (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∀ u, 0 < gap h (x + t • (y - x)) u := by
    rcases ht.2.eq_or_lt with rfl | hl
    · simpa only [one_smul, add_sub_cancel] using (mem_interior_iff hc).mp hy
    exact positive_segment hx (interior_subset hy) ⟨ht.1, hl⟩
  have hd (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (d t) t :=
    hasDerivAt_energy μ hk hc (y - x) (H t ht)
  obtain ⟨c, hc', he'⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have hpos : 0 < d c := by
    have := moment_strict μ hk hc (sub_ne_zero.mpr he) hc'.1 hx (H c (Ioo_subset_Icc_self hc'))
    rwa [hm, inner_zero_right] at this
  rw [he'] at hpos
  simpa [f, sub_nonneg] using hpos.le

omit [μ.IsOpenPosMeasure] in
private theorem moment_continuous (k : ℕ) (hc : Continuous h) {τ : ℝ}
    (hx : ∀ u, 0 < gap (interpolate h τ) x u) :
    (∀ᶠ t in 𝓝 τ, ∀ u, 0 < gap (interpolate h t) x u) ∧
    ContinuousAt (fun t => moment μ k (interpolate h t) x) τ := by
  let G := fun t => gap (interpolate h t) x
  have hG : Continuous G.uncurry := by
    unfold Function.uncurry G gap interpolate
    fun_prop
  have hp := pos_near (x := τ) hG hx
  refine ⟨hp, ?_⟩
  obtain ⟨r, hr, hpos⟩ := nhds_basis_closedBall.eventually_iff.mp hp
  let D := fun (t : closedBall τ r) (u : Sphere E) => (G t.val u ^ k)⁻¹ • u.val
  have hd : Continuous D.uncurry := by
    have H : Continuous (fun p : closedBall τ r × Sphere E => G p.1.val p.2) :=
      hG.comp ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd)
    exact ((H.pow k).inv₀ (fun p => (pow_pos (hpos p.1.prop p.2) _).ne')).smul
      (continuous_subtypeVal.comp continuous_snd)
  apply ContinuousWithinAt.continuousAt _ (closedBall_mem_nhds _ hr)
  apply ContinuousOn.continuousWithinAt _ (mem_closedBall_self hr.le)
  rw [continuousOn_iff_continuous_domRestrict]
  have hI := continuous_parametric_integral_of_continuous (μ := μ) hd isCompact_univ
  simp only [setIntegral_univ] at hI
  exact hI

private theorem exclude_limit (hk : 0 < k) (hc : Continuous h) {τ : ℝ}
    (hx : EntropyPoint μ k (interpolate h τ) x) {q : E} (hn : q ≠ x) :
    ∀ᶠ p : ℝ × E in 𝓝 (τ, q), ¬ EntropyPoint μ k (interpolate h p.1) p.2 := by
  by_cases hq : q ∈ body (interpolate h τ)
  case neg =>
    change ¬ ∀ u : Sphere E, ⟪q, u.val⟫ ≤ interpolate h τ u at hq
    push Not at hq
    obtain ⟨u, hu⟩ := hq
    have hG : Continuous (fun p : ℝ × E => gap (interpolate h p.1) p.2 u) := by
      unfold gap interpolate
      fun_prop
    filter_upwards [(hG.tendsto (τ, q)).eventually_lt_const (sub_neg.mpr hu)] with p hp
    exact fun he => hp.not_ge ((mem_interior_iff (interpolate_continuous hc p.1)).mp he.1 u).le
  let w := x + (1 / 2 : ℝ) • (q - x)
  have hτ := interpolate_continuous hc τ
  have hpos := (mem_interior_iff hτ).mp hx.1
  have hw : ∀ u, 0 < gap (interpolate h τ) w u :=
    positive_segment hpos hq ⟨by norm_num, by norm_num⟩
  obtain ⟨hnear, hcont⟩ := moment_continuous μ k hc hw
  have H : 0 < ⟪q - w, moment μ k (interpolate h τ) w⟫ := by
    have he := moment_strict μ hk hτ (sub_ne_zero.mpr hn) (by norm_num : (0 : ℝ) < 1 / 2)
      hpos hw
    rw [EntropyPoint.moment_eq_zero μ hk hτ hx, inner_zero_right] at he
    rw [show q - w = (1 / 2 : ℝ) • (q - x) by unfold w; module, real_inner_smul_left]
    exact mul_pos (by norm_num) he
  have HD : ContinuousAt (fun p : ℝ × E => ⟪p.2 - w, moment μ k (interpolate h p.1) w⟫)
      (τ, q) := (continuousAt_snd.sub continuousAt_const).inner
        (hcont.comp_of_eq continuousAt_fst rfl)
  have ht : Tendsto Prod.fst (𝓝 (τ, q)) (𝓝 τ) := continuousAt_fst
  filter_upwards [ht.eventually hnear, HD.eventually_const_lt H] with p hp hgt
  intro he
  have hn' : p.2 - w ≠ 0 := by
    intro he'
    simp [he'] at hgt
  have hi := interpolate_continuous hc p.1
  have H' := moment_strict μ hk hi hn' zero_lt_one hp
    (by simpa only [one_smul, add_sub_cancel] using (mem_interior_iff hi).mp he.1)
  rw [one_smul, add_sub_cancel, EntropyPoint.moment_eq_zero μ hk hi he, inner_zero_right] at H'
  exact H'.not_ge hgt.le

/-- Continuity of the entropy point throughout the homotopy. The bound
confines every possible limit to a fixed compact ball. -/
theorem continuousOn_entropy (hk : 0 < k) (hc : Continuous h) {z : ℝ → E}
    (hz : ∀ τ ∈ Icc (0 : ℝ) 1, EntropyPoint μ k (interpolate h τ) (z τ))
    (hb : ∃ M, ∀ τ ∈ Icc (0 : ℝ) 1, ‖z τ‖ ≤ M) :
    ContinuousOn z (Icc (0 : ℝ) 1) := by
  obtain ⟨M, hM⟩ := hb
  intro τ hτ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hU : ∀ᶠ t in 𝓝 τ, ∀ q ∈ closedBall (0 : E) M,
      EntropyPoint μ k (interpolate h t) q → dist q (z τ) < ε := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro q _
    by_cases hn : q = z τ
    · have hlt := ((continuous_snd.tendsto (τ, q)).dist tendsto_const_nhds).eventually_lt_const
        (show dist q (z τ) < ε by simpa [hn])
      exact hlt.mono (fun _ h _ => h)
    exact (exclude_limit μ hk hc (hz τ hτ) hn).mono fun _ h h' => (h h').elim
  filter_upwards [hU.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
  exact ht (z t) (mem_closedBall_zero_iff.mpr (hM t ht')) (hz t ht')

/-- Continuity at the endpoint of the interpolated family. The Hausdorff limit
and the first variation suffice, even when the limiting gap vanishes at points
of the sphere for other translations. -/
theorem entropyContinuity (hk : 0 < k) (hc : Continuous h) : EntropyContinuity μ k h := by
  intro z hz hdist
  have hx := hz 1 (right_mem_Icc.mpr zero_le_one)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : ∀ᶠ p : ℝ × E in 𝓝 (1, 0), ∀ q ∈ body h,
      EntropyPoint μ k (interpolate h p.1) (q + p.2) → dist (q + p.2) (z 1) < ε := by
    apply (compact_body hc).eventually_forall_of_forall_eventually
    intro q _
    have H : Continuous (fun p : (ℝ × E) × E => (p.1.1, p.2 + p.1.2)) := by fun_prop
    have ht : Tendsto (fun p : (ℝ × E) × E => (p.1.1, p.2 + p.1.2))
        (𝓝 ((1, 0), q)) (𝓝 (1, q)) := by simpa using H.tendsto ((1, 0), q)
    by_cases hn : q = z 1
    · have hlt := (ht.snd_nhds.dist tendsto_const_nhds).eventually_lt_const
        (show dist q (z 1) < ε by simpa [hn])
      exact hlt.mono (fun _ h _ => h)
    exact (ht.eventually (exclude_limit μ hk hc hx hn)).mono fun _ h h' => (h h').elim
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hU
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  filter_upwards [ht.eventually (eventually_ge_nhds zero_lt_one), self_mem_nhdsWithin,
    ht.eventually (ball_mem_nhds _ hr), hdist.eventually_lt_const hr] with t ht0 ht1 hnear hD
  have he := hz t ⟨ht0, (show t < 1 from ht1).le⟩
  have hy := interior_subset he.1
  rw [interpolate_one] at hx
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_, hy⟩ ⟨_, interior_subset hx.1⟩
    (compact_body (interpolate_continuous hc t)).isBounded (compact_body hc).isBounded
  obtain ⟨q, hq, hd⟩ := exists_dist_lt_of_hausdorffDist_lt hy hD hf
  have hlt : dist (t, z t - q) ((1 : ℝ), (0 : E)) < r := by
    rw [Prod.dist_eq, dist_zero_right, ← dist_eq_norm]
    exact max_lt hnear hd
  simpa only [add_sub_cancel] using hball hlt q hq (by simpa only [add_sub_cancel] using he)

theorem entropyContinuity_root {φ : E → ℝ} (hk : 0 < k)
    (hc : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val) (hp : ∀ u : Sphere E, 0 < φ u.val) :
    EntropyContinuity μ k (root k φ) := by
  have hc' : Continuous (fun x : Sphere E => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  exact entropyContinuity μ hk (hc'.rpow_const (fun x => Or.inl (hp x).ne'))

end ChristoffelMinkowski.Approximation
