module

public import ChristoffelMinkowski.Circle

/-!
# Translations in the approximation argument of Section 7

We work on the unit sphere of a finite-dimensional real inner product space.
For the interior minimizer in Lemma 7.1 we prove the moment condition by
differentiation and the strict support Hessian inequality on great circles.
We also prove smooth convergence of the data when the translations tend to zero.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.Homotopy

/-- For k > 1 the potential in Lemma 7.1 is divided by k − 1. -/
@[expose] def potential (k : ℕ) (x : ℝ) : ℝ :=
  if k = 1 then -Real.log x else (x ^ (k - 1))⁻¹ / (k - 1 : ℕ)

lemma continuous_potential {X : Type*} [TopologicalSpace X] {g : X → ℝ}
    (k : ℕ) (hg : Continuous g) (hp : ∀ x, 0 < g x) :
    Continuous (fun x => potential k (g x)) := by
  unfold potential
  split_ifs
  · exact (hg.log (fun x => (hp x).ne')).neg
  · exact ((hg.pow _).inv₀ (fun x => (pow_pos (hp x) _).ne')).div_const _

private lemma deriv_potential {k : ℕ} (hk : 0 < k) {g : ℝ → ℝ} {a t : ℝ}
    (hg : HasDerivAt g (-a) t) (hp : 0 < g t) :
    HasDerivAt (fun x => potential k (g x)) ((g t ^ k)⁻¹ * a) t := by
  match k with
  | 0 => omega
  | 1 =>
    simp only [potential, ite_true, pow_one]
    exact (hg.log hp.ne').neg.congr_deriv (by ring)
  | j + 2 =>
    simp only [potential, show j + 2 ≠ 1 by omega, ite_false, show j + 2 - 1 = j + 1 by omega]
    refine (((hg.fun_pow (j + 1)).inv (pow_pos hp _).ne').div_const _).congr_deriv ?_
    simp only [Nat.add_sub_cancel, pow_succ]
    have hj : (↑(j + 1) : ℝ) ≠ 0 := by positivity
    field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Density of the translated data in Lemma 7.1. -/
@[expose] def density (k : ℕ) (h : (sphere (0 : E) 1) → ℝ) (z : E) (u : (sphere (0 : E) 1)) : ℝ := (gap h z u ^ k)⁻¹

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure (sphere (0 : E) 1))

/-- The first moment of the translated data. -/
@[expose] def moment (k : ℕ) (h : (sphere (0 : E) 1) → ℝ) (z : E) : E :=
  ∫ u, density k h z u • (u : E) ∂μ

/-- The integral minimized over translations. -/
@[expose] def energy (k : ℕ) (h : (sphere (0 : E) 1) → ℝ) (z : E) : ℝ :=
  ∫ u, potential k (gap h z u) ∂μ

variable [IsFiniteMeasure μ] {h : (sphere (0 : E) 1) → ℝ} {z : E} {k : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma continuous_density (hh : Continuous h) (hz : ∀ u, 0 < gap h z u) :
    Continuous (density k h z) := by
  have hc : Continuous (gap h z) := hh.sub (continuous_const.inner continuous_subtypeVal)
  exact (hc.pow k).inv₀ (fun u => (pow_pos (hz u) _).ne')

lemma inner_moment (hh : Continuous h) (hz : ∀ u, 0 < gap h z u) (k : ℕ) (v : E) :
    ⟪v, moment μ k h z⟫ = ∫ u, density k h z u * ⟪v, (u : E)⟫ ∂μ := by
  have hc : Continuous (fun u => density k h z u • (u : E)) :=
    (continuous_density (k := k) hh hz).smul continuous_subtypeVal
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  unfold moment
  rw [← integral_inner (𝕜 := ℝ) hi v]
  simp only [real_inner_smul_right]

/-- The directional derivative of the integral is the corresponding component
of the first moment. Positivity on the compact sphere justifies differentiation
under the integral sign. -/
theorem hasDerivAt_energy (hk : 0 < k) (hh : Continuous h) (v : E) {t : ℝ}
    (ht : ∀ u, 0 < gap h (z + t • v) u) :
    HasDerivAt (fun s : ℝ => energy μ k h (z + s • v))
      ⟪v, moment μ k h (z + t • v)⟫ t := by
  let g := fun (s : ℝ) => gap h (z + s • v)
  let F := fun (s : ℝ) u => potential k (g s u)
  let D := fun (s : ℝ) u => (g s u ^ k)⁻¹ * ⟪v, (u : E)⟫
  have hc : Continuous g.uncurry := by
    unfold Function.uncurry g gap
    fun_prop
  have H := pos_near (x := t) hc ht
  obtain ⟨r, hr, hpos⟩ := nhds_basis_closedBall.eventually_iff.mp H
  have hD : ContinuousOn D.uncurry (closedBall t r ×ˢ univ) := by
    refine ContinuousOn.mul ((hc.continuousOn.pow k).inv₀ ?_) ?_
    · exact fun w hw => (pow_pos (hpos hw.1 w.2) _).ne'
    · exact (continuous_const.inner (continuous_subtypeVal.comp continuous_snd)).continuousOn
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t r).prod isCompact_univ).exists_bound_of_continuousOn hD
  have hF : ∀ᶠ s in 𝓝 t, Continuous (F s) := by
    filter_upwards [H] with s hs
    exact continuous_potential k (hc.comp (continuous_const.prodMk continuous_id)) hs
  rw [inner_moment μ hh ht]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := D) (bound := fun _ => M) (closedBall_mem_nhds t hr)
    (hF.mono fun _ hF' => hF'.aestronglyMeasurable)
    (hF.self_of_nhds.integrable_of_hasCompactSupport (.of_compactSpace _))
    ?_ ?_ (integrable_const _) ?_).2
  · have hd : Continuous (D t) :=
      (continuous_density hh ht).mul (continuous_const.inner continuous_subtypeVal)
    exact hd.aestronglyMeasurable
  · exact Eventually.of_forall fun u s hs => hM (s, u) ⟨hs, mem_univ _⟩
  · refine Eventually.of_forall fun u s hs =>
      deriv_potential (g := fun w => g w u) hk ?_ (hpos hs u)
    simp only [g, gap, inner_add_left, real_inner_smul_left]
    simpa using (((hasDerivAt_id' s).mul_const ⟪v, (u : E)⟫).const_add
      ⟪z, (u : E)⟫).const_sub (h u)

theorem moment_eq_zero_of_isLocalMin (hk : 0 < k) (hh : Continuous h)
    (hz : ∀ u, 0 < gap h z u) (hm : IsLocalMin (energy μ k h) z) :
    moment μ k h z = 0 := by
  let v := moment μ k h z
  have hm' : IsLocalMin (energy μ k h) (z + (0 : ℝ) • v) := by simpa
  have hc : ContinuousAt (fun s : ℝ => z + s • v) 0 := by fun_prop
  have hd := hasDerivAt_energy μ (z := z) hk hh v (t := 0) (by simpa only [zero_smul, add_zero] using hz)
  have := (hm'.comp_continuous (g := fun s : ℝ => z + s • v) (b := 0) hc).hasDerivAt_eq_zero hd
  simpa [v] using this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma unit_direction {v : E} (hv : v ≠ 0) :
    ∃ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ = ‖v‖ := by
  have hn := norm_pos_iff.mpr hv
  refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_⟩
  · simp [norm_smul, hn.ne']
  · change ⟪v, ‖v‖⁻¹ • v⟫ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

variable [μ.IsOpenPosMeasure]

/-- The directional derivative is strictly increasing on every nonconstant
line segment of admissible translations. -/
theorem moment_strict (hk : 0 < k) (hh : Continuous h) {v : E} (hv : v ≠ 0)
    {t : ℝ} (ht : 0 < t) (hz : ∀ u, 0 < gap h z u)
    (hw : ∀ u, 0 < gap h (z + t • v) u) :
    ⟪v, moment μ k h z⟫ < ⟪v, moment μ k h (z + t • v)⟫ := by
  let w := z + t • v
  let F := fun (y : E) (u : sphere (0 : E) 1) => density k h y u * ⟪v, (u : E)⟫
  have hc : ∀ y, (∀ u, 0 < gap h y u) → Continuous (F y) := fun _ hy =>
    (continuous_density hh hy).mul (continuous_const.inner continuous_subtypeVal)
  have hc₁ := hc z hz
  have hc₂ := hc w hw
  have hlt : ∀ u : sphere (0 : E) 1, ⟪v, (u : E)⟫ ≠ 0 → F z u < F w u := by
    intro u hu
    have hg : gap h w u = gap h z u - t * ⟪v, (u : E)⟫ := by
      simp only [w, gap, inner_add_left, real_inner_smul_left]
      ring
    rcases lt_or_gt_of_ne hu with hu | hu
    · apply mul_lt_mul_of_neg_right _ hu
      exact (inv_lt_inv₀ (pow_pos (hw u) k) (pow_pos (hz u) k)).mpr
        (pow_lt_pow_left₀ (hg.symm ▸ lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hu)))
          (hz u).le hk.ne')
    · apply mul_lt_mul_of_pos_right _ hu
      exact (inv_lt_inv₀ (pow_pos (hz u) k) (pow_pos (hw u) k)).mpr
        (pow_lt_pow_left₀ (hg.symm ▸ sub_lt_self _ (mul_pos ht hu)) (hw u).le hk.ne')
  obtain ⟨u, hu⟩ := unit_direction hv
  rw [inner_moment μ hh hz, inner_moment μ hh hw]
  change (∫ u, F z u ∂μ) < ∫ u, F w u ∂μ
  rw [← sub_pos, ← integral_sub (hc₂.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc₁.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hc' : Continuous (fun x => F w x - F z x) := hc₂.sub hc₁
  refine integral_pos_of_integrable_nonneg_ne_zero hc'
    (hc'.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    (sub_pos.mpr (hlt u (hu ▸ (norm_pos_iff.mpr hv).ne'))).ne'
  intro x
  by_cases hx : ⟪v, (x : E)⟫ = 0
  · simp [F, hx]
  · exact sub_nonneg.mpr (hlt x hx).le

theorem moment_unique (hk : 0 < k) (hh : Continuous h) {w : E}
    (hz : ∀ u, 0 < gap h z u) (hw : ∀ u, 0 < gap h w u)
    (hm : moment μ k h z = 0) (hm' : moment μ k h w = 0) : z = w := by
  by_contra hn
  have he : z + (1 : ℝ) • (w - z) = w := by rw [one_smul, add_sub_cancel]
  have H := moment_strict μ hk hh (sub_ne_zero.mpr (Ne.symm hn)) zero_lt_one hz
    (by rw [he]; exact hw)
  simp [hm, hm'] at H

section Geometry

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (u v : sphere (0 : E) 1) (ho : ⟪(u : E), (v : E)⟫ = 0)

private lemma root_density {x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    ((x ^ k)⁻¹ : ℝ) ^ (-(1 : ℝ) / k) = x := by
  rw [Real.inv_rpow (pow_pos hx _).le, ← Real.rpow_natCast_mul hx.le,
    show (k : ℝ) * (-(1 : ℝ) / k) = -1 by field_simp, Real.rpow_neg_one, inv_inv]

lemma density_root {x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    ((x ^ (-(1 : ℝ) / k)) ^ k)⁻¹ = x := by
  rw [← Real.rpow_mul_natCast hx.le,
    show (-(1 : ℝ) / k) * k = -1 by field_simp, Real.rpow_neg_one, inv_inv]

theorem strict_radius {τ r : ℝ} (hk : 0 < k) (ht : τ ∈ Ico (0 : ℝ) 1)
    (hz : ∀ x, 0 < gap (interpolate h τ) z x)
    (hh : HasRadius u v ho h r) (hr : 0 ≤ r) :
    ∃ R > 0, HasRadius u v ho
      (fun x => density k (interpolate h τ) z x ^ (-(1 : ℝ) / k)) R := by
  have he : (fun x => density k (interpolate h τ) z x ^ (-(1 : ℝ) / k)) =
      gap (interpolate h τ) z := funext (fun x => root_density hk (hz x))
  rw [he]
  exact ⟨_, add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2) (mul_nonneg ht.1 hr),
    radius_interpolate u v ho z hh⟩

theorem norm_translation_le {τ M : ℝ} (ht : τ ∈ Icc (0 : ℝ) 1) (hM : 0 ≤ M)
    (hh : ∀ x, h x ≤ M) (hz : ∀ x, 0 < gap (interpolate h τ) z x) :
    ‖z‖ ≤ 1 + M := by
  by_cases hn : z = 0
  · rw [hn, norm_zero]
    positivity
  obtain ⟨x, hx⟩ := unit_direction hn
  have H := hz x
  rw [gap, interpolate, hx] at H
  linarith [ht.1, mul_le_mul_of_nonneg_left (hh x) ht.1, mul_le_of_le_one_left hM ht.2]

end Geometry

/-- For an arbitrary τ < 1, the existence of an interior minimizer
as in the proof of Lemma 7.1 suffices. Here h is the reciprocal of the k-th
root of the prescribed density. -/
theorem lemma_7_1_of_minimizer (hk : 0 < k) {τ : ℝ} (ht : τ ∈ Ico (0 : ℝ) 1)
    (hh : Continuous h) (hp : ∀ x, 0 < h x)
    (hweak : ∀ (u v : sphere (0 : E) 1) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, HasRadius u v ho h r)
    (hmin : ∃ z, (∀ x, 0 < gap (interpolate h τ) z x) ∧
      IsLocalMin (energy μ k (interpolate h τ)) z) :
    ∃! z, (∀ x, 0 < gap (interpolate h τ) z x) ∧
      moment μ k (interpolate h τ) z = 0 ∧ ‖z‖ ≤ 1 + sSup (range h) ∧
      ∀ (u v : sphere (0 : E) 1) (ho : ⟪u.val, v.val⟫ = 0),
        ∃ R > 0, HasRadius u v ho
          (fun x => density k (interpolate h τ) z x ^ (-(1 : ℝ) / k)) R := by
  obtain ⟨z, hz, hm⟩ := hmin
  have hi : Continuous (interpolate h τ) := continuous_const.add (continuous_const.mul hh)
  have he := moment_eq_zero_of_isLocalMin μ hk hi hz hm
  have hb (x) : h x ≤ sSup (range h) :=
    le_csSup (isCompact_range hh).bddAbove (mem_range_self x)
  refine ⟨z, ⟨hz, he, ?_, ?_⟩, ?_⟩
  · have hM : 0 ≤ sSup (range h) := by
      by_cases hn : Nonempty (sphere (0 : E) 1)
      · exact (hp hn.some).le.trans (hb _)
      · have : range h = ∅ := by
          ext x
          exact iff_of_false (fun ⟨y, _⟩ => hn ⟨y⟩) (notMem_empty _)
        simp [this]
    exact norm_translation_le (Ico_subset_Icc_self ht) hM hb hz
  · intro u v ho
    obtain ⟨r, hr, hR⟩ := hweak u v ho
    exact strict_radius u v ho hk ht hz hR hr
  · exact fun w hw => moment_unique μ hk hi hw.1 hz hw.2.1 he

section Smooth

omit [MeasurableSpace E] [BorelSpace E]

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [FiniteDimensional ℝ E] in
private lemma smooth_partial_derivative {F : A → E → ℝ} {a : A} {x : E}
    (hF : ContDiffAt ℝ ∞ F.uncurry (a, x)) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun w : A × E => iteratedFDeriv ℝ m (F w.1) w.2) (a, x) := by
  induction m with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.contDiff.contDiffAt.comp _ hF
  | succ m ih =>
    let G := fun (w : A × E) y => iteratedFDeriv ℝ m (F w.1) y
    have hc : ContDiffAt ℝ ∞ G.uncurry ((a, x), x) := by
      exact ih.comp (f := fun w : (A × E) × E => (w.1.1, w.2)) ((a, x), x)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd := ContDiffAt.fderiv (x₀ := (a, x)) (f := G) (g := Prod.snd)
      (m := ∞) hc contDiffAt_snd (by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) ℝ).symm.contDiff.contDiffAt.comp _ hd

lemma uniform_partial_derivative {F : A → E → ℝ} {a : A}
    (hF : ∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ ∞ F.uncurry (a, x)) (m : ℕ) :
    TendstoUniformlyOn (fun p => iteratedFDeriv ℝ m (F p))
      (iteratedFDeriv ℝ m (F a)) (𝓝 a) (sphere (0 : E) 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro x hx
  let D := fun w : A × E => iteratedFDeriv ℝ m (F w.1) w.2
  have hc : ContinuousAt D (a, x) := (smooth_partial_derivative (hF x hx) m).continuousAt
  have hc' : ContinuousAt (fun w : A × E => D (a, w.2)) (a, x) :=
    hc.comp_of_eq (f := fun w : A × E => (a, w.2)) (continuous_const.prodMk continuous_snd).continuousAt rfl
  exact (hc'.tendsto.dist hc.tendsto).eventually (gt_mem_nhds (by simpa using hε))

/-- The extension of the approximating density associated with an extension
of the original data to a neighborhood of the sphere. -/
@[expose] def extension (k : ℕ) (φ : E → ℝ) (p : ℝ × E) (x : E) : ℝ :=
  ((1 - p.1 + p.1 * φ x ^ (-(1 : ℝ) / k) - ⟪p.2, x⟫) ^ k)⁻¹

omit [FiniteDimensional ℝ E] in
theorem extension_restrict (φ : E → ℝ) (τ : ℝ) (z : E) (x : sphere (0 : E) 1) :
    extension k φ (τ, z) x =
      density k (interpolate (fun u => φ u ^ (-(1 : ℝ) / k)) τ) z x := rfl

omit [FiniteDimensional ℝ E] in
theorem smooth_extension {φ : E → ℝ} {x : E} (hc : ContDiffAt ℝ ∞ φ x)
    (hp : 0 < φ x) {p : ℝ × E}
    (hg : 0 < 1 - p.1 + p.1 * φ x ^ (-(1 : ℝ) / k) - ⟪p.2, x⟫) :
    ContDiffAt ℝ ∞ (extension k φ).uncurry (p, x) := by
  have hf : ContDiffAt ℝ ∞ (fun w : (ℝ × E) × E => φ w.2 ^ (-(1 : ℝ) / k)) (p, x) :=
    (hc.rpow_const_of_ne hp.ne').comp (f := Prod.snd) (p, x) contDiffAt_snd
  have ht : ContDiffAt ℝ ∞ (fun w : (ℝ × E) × E => w.1.1) (p, x) := by fun_prop
  have hi : ContDiffAt ℝ ∞ (fun w : (ℝ × E) × E => ⟪w.1.2, w.2⟫) (p, x) :=
    ContDiffAt.inner ℝ (contDiffAt_snd.comp _ contDiffAt_fst) contDiffAt_snd
  exact ((((contDiffAt_const (c := (1 : ℝ))).sub ht).add (ht.mul hf)).sub hi |>.pow k).inv
    (pow_pos hg k).ne'

/-- For smooth ambient data, all spatial derivatives of the extensions
converge uniformly on the sphere. No differentiability of z in τ is needed. -/
theorem smooth_convergence (hk : 0 < k) {φ : E → ℝ}
    (hc : ∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ ∞ φ x)
    (hp : ∀ x ∈ sphere (0 : E) 1, 0 < φ x)
    {z : ℝ → E} (hz : Tendsto z (𝓝 1) (𝓝 0)) (m : ℕ) :
    TendstoUniformlyOn (fun τ => iteratedFDeriv ℝ m (extension k φ (τ, z τ)))
      (iteratedFDeriv ℝ m φ) (𝓝 1) (sphere (0 : E) 1) := by
  have hs : ∀ x ∈ sphere (0 : E) 1,
      ContDiffAt ℝ ∞ (extension k φ).uncurry ((1, 0), x) := by
    intro x hx
    apply smooth_extension (hc x hx) (hp x hx)
    simpa using Real.rpow_pos_of_pos (hp x hx) (-(1 : ℝ) / k)
  have he (x) (hx : x ∈ sphere (0 : E) 1) :
      iteratedFDeriv ℝ m φ x = iteratedFDeriv ℝ m (extension k φ (1, 0)) x := by
    have H : extension k φ (1, 0) =ᶠ[𝓝 x] φ := by
      filter_upwards [continuousAt_const.eventually_lt (hc x hx).continuousAt (hp x hx)] with y hy
      simpa only [extension, sub_self, zero_add, one_mul, inner_zero_left, sub_zero]
        using density_root hk hy
    exact (H.iteratedFDeriv ℝ m).self_of_nhds.symm
  have hu := uniform_partial_derivative hs m
  have ht : Tendsto (fun τ => (τ, z τ)) (𝓝 1) (𝓝 (1, 0)) := tendsto_id.prodMk_nhds hz
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  filter_upwards [ht.eventually (hu ε hε)] with τ hτ
  intro x hx
  rw [he x hx]
  exact hτ x hx

end Smooth

end ChristoffelMinkowski.Homotopy
