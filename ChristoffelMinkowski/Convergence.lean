module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence of a flow with a decreasing energy

At the end of Section 6 of Bryan, Ivaki and Scheuer, the states are hypersurfaces
translated to have centroid at the origin. The energy is the integral of the support
function against the prescribed density. We separate the time regularity needed
to pass from convergence of the energy to stationarity of every limit point.
-/

public section

open Filter Set Topology

namespace ChristoffelMinkowski

/-- If a differentiable function has a finite limit at infinity and its derivative
is uniformly continuous on the positive half-line, the derivative tends to zero. -/
theorem tendsto_derivative_zero {f d : ℝ → ℝ} {a : ℝ}
    (hf : Tendsto f atTop (𝓝 a))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (d t) t)
    (hu : UniformContinuousOn d (Ici 0)) :
    Tendsto d atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (ε / 2) (half_pos hε)
  -- Compare the derivative with the slope on [t, t + δ].
  have hshift : Tendsto (fun t => f (t + δ)) atTop (𝓝 a) :=
    hf.comp (tendsto_atTop_add_const_right atTop δ tendsto_id)
  have hs : Tendsto (fun t => (f (t + δ) - f t) / δ) atTop (𝓝 0) := by
    simpa only [sub_self, zero_div] using (hshift.sub hf).div_const δ
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    Metric.tendsto_nhds.mp hs (ε / 2) (half_pos hε)] with t ht ht'
  have hc : ContinuousOn f (Icc t (t + δ)) :=
    fun u hu' => (hd u (ht.trans_le hu'.1)).continuousAt.continuousWithinAt
  obtain ⟨c, htc, hdc⟩ := exists_hasDerivAt_eq_slope f d (lt_add_of_pos_right t hδ) hc
    (fun u hu' => hd u (ht.trans hu'.1))
  have hdist : dist t c < δ := by
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr htc.1)]
    exact sub_lt_iff_lt_add'.mpr htc.2
  have hsmall := hmod t ht.le c (ht.trans htc.1).le hdist
  have hc' : dist (d c) 0 < ε / 2 := by
    rw [hdc, add_sub_cancel_left]
    exact ht'
  exact (dist_triangle (d t) (d c) 0).trans_lt
    ((add_lt_add hsmall hc').trans_eq (add_halves ε))

/-- A nonpositive derivative and a lower bound for positive times suffice for convergence
of the energy. No time regularity at zero is required. -/
theorem energy_has_limit {f d : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (d t) t)
    (hn : ∀ t : ℝ, 0 < t → d t ≤ 0)
    (hb : BddBelow (f '' Ioi 0)) :
    ∃ a : ℝ, Tendsto f atTop (𝓝 a) := by
  have hanti : AntitoneOn f (Ioi 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Ioi 0)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hn t (interior_subset ht))
  have hm (t : ℝ) : max t 1 ∈ Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_right t 1)
  have ha : Antitone (fun t => f (max t 1)) :=
    fun s t hst => hanti (hm s) (hm t) (max_le_max hst le_rfl)
  have hsub : range (fun t => f (max t 1)) ⊆ f '' Ioi 0 := by
    rintro _ ⟨t, rfl⟩
    exact ⟨_, hm t, rfl⟩
  refine ⟨_, (tendsto_atTop_ciInf ha (hb.mono hsub)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  exact congrArg f (max_eq_left ht)

variable {X : Type*} [TopologicalSpace X] {K : Set X} {z : ℝ → X} {E D : X → ℝ}

/-- Every limit point in the compact set has the limiting value of a continuous observable. -/
theorem observable_at_cluster_point {x : X} {a : ℝ}
    (hz : ∀ᶠ t in atTop, z t ∈ K) (hE : ContinuousOn E K)
    (ha : Tendsto (fun t => E (z t)) atTop (𝓝 a))
    (hx : x ∈ K) (hlim : MapClusterPt x atTop z) : E x = a := by
  have hmem : map z atTop ≤ 𝓟 K := le_principal_iff.mpr hz
  have hsub : 𝓝 x ⊓ map z atTop ≤ 𝓝[K] x := inf_le_inf_left _ hmem
  have : NeBot (𝓝 x ⊓ map z atTop) := hlim
  have h₁ : Tendsto E (𝓝 x ⊓ map z atTop) (𝓝 (E x)) := (hE x hx).mono_left hsub
  have h₂ : Tendsto E (map z atTop) (𝓝 a) := tendsto_map' ha
  exact tendsto_nhds_unique h₁ (h₂.mono_left inf_le_right)

/-- Uniform continuity in time may be checked in a weaker topology, for instance
by estimating the support function in the uniform norm on the sphere. -/
theorem uniformContinuousOn_observable {Y : Type*} [UniformSpace Y] [T2Space Y] {ψ : X → Y}
    (hK : IsCompact K) (hz : ∀ t : ℝ, 0 ≤ t → z t ∈ K) (hD : ContinuousOn D K)
    (hψ : ContinuousOn ψ K) (hi : InjOn ψ K)
    (hu : UniformContinuousOn (fun t => ψ (z t)) (Ici 0)) :
    UniformContinuousOn (fun t => D (z t)) (Ici 0) := by
  have : Nonempty X := ⟨z 0⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let d := D ∘ Function.invFunOn ψ K
  have heq (x : X) (hx : x ∈ K) : d (ψ x) = D x :=
    congrArg D (hi.leftInvOn_invFunOn hx)
  have he := hψ.domRestrict.isClosedEmbedding (injOn_iff_injective.mp hi)
  have hc : ContinuousOn d (ψ '' K) := by
    rw [← range_domRestrict, ← image_univ, he.isInducing.continuousOn_image_iff]
    exact hD.domRestrict.continuousOn.congr fun x _ => heq x x.property
  have hd := (hK.image_of_continuousOn hψ).uniformContinuousOn_of_continuous hc
  exact (hd.comp hu (fun t ht => ⟨z t, hz t ht, rfl⟩)).congr fun t ht => heq _ (hz t ht)

/-- All cluster points in the compact set lie on one energy level and have zero
energy derivative. Uniqueness of stationary states is unnecessary here. -/
theorem stationary_cluster_points
    (hK : IsCompact K) (hz : ∀ t : ℝ, 0 ≤ t → z t ∈ K)
    (hE : ContinuousOn E K) (hD : ContinuousOn D K)
    (hu : UniformContinuousOn (fun t => D (z t)) (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => E (z s)) (D (z t)) t)
    (hn : ∀ t : ℝ, 0 < t → D (z t) ≤ 0) :
    ∃ a : ℝ, Tendsto (fun t => E (z t)) atTop (𝓝 a) ∧
      Tendsto (fun t => D (z t)) atTop (𝓝 0) ∧
      ∀ x ∈ K, MapClusterPt x atTop z → D x = 0 ∧ E x = a := by
  have hb : BddBelow ((fun t => E (z t)) '' Ioi 0) := by
    apply (hK.image_of_continuousOn hE).bddBelow.mono
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨z t, hz t (le_of_lt ht), rfl⟩
  obtain ⟨a, ha⟩ := energy_has_limit hd hn hb
  have hzero := tendsto_derivative_zero ha hd hu
  have hmem : ∀ᶠ t in atTop, z t ∈ K := (eventually_ge_atTop 0).mono hz
  exact ⟨a, ha, hzero, fun _ hx hlim =>
    ⟨observable_at_cluster_point hmem hD hzero hx hlim,
     observable_at_cluster_point hmem hE ha hx hlim⟩⟩

/-- A compact orbit converges if stationary states on each energy level are unique.
In the geometric application the uniqueness hypothesis concerns translated bodies. -/
theorem tendsto_stationary_of_unique
    (hK : IsCompact K) (hz : ∀ t : ℝ, 0 ≤ t → z t ∈ K)
    (hE : ContinuousOn E K) (hD : ContinuousOn D K)
    (hu : UniformContinuousOn (fun t => D (z t)) (Ici 0))
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun s => E (z s)) (D (z t)) t)
    (hn : ∀ t : ℝ, 0 < t → D (z t) ≤ 0)
    (huniq : ∀ x ∈ K, ∀ y ∈ K, D x = 0 → D y = 0 → E x = E y → x = y) :
    ∃ x ∈ K, D x = 0 ∧ Tendsto z atTop (𝓝 x) := by
  obtain ⟨_, _, _, hall⟩ := stationary_cluster_points hK hz hE hD hu hd hn
  have hmem : ∀ᶠ t in atTop, z t ∈ K := (eventually_ge_atTop 0).mono hz
  obtain ⟨x, hx, hlim⟩ := hK.exists_mapClusterPt (u := z) (f := atTop) (le_principal_iff.mpr hmem)
  obtain ⟨hdx, hex⟩ := hall x hx hlim
  refine ⟨x, hx, hdx, hK.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro y hy hlim'
  obtain ⟨hdy, hey⟩ := hall y hy hlim'
  exact huniq y hy x hx hdy hdx (hey.trans hex.symm)

end ChristoffelMinkowski
