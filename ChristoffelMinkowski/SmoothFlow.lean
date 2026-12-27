module

public import ChristoffelMinkowski.PrincipalLimit

/-!
# From uniform estimates to smooth convergence in Section 6

The smooth bounds in Lemma 6.5 imply continuity of every spatial derivative
on the compact family. For the ambient extensions we use pointwise continuity
at order zero. For instance, one may extend the supports homogeneously.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski

theorem Compactness.continuous_derivatives {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E → V → ℝ} {K : Set E} {U : Set V} {M : ℕ → ℝ}
    (hu : IsOpen U) (hs : sphere (0 : V) 1 ⊆ U)
    (hp : ∀ w ∈ U, ContinuousOn (fun y => f y w) K)
    (hd : ∀ y ∈ K, ContDiffOn ℝ ∞ (f y) U)
    (hb : ∀ m y, y ∈ K → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (f y) w‖ ≤ M m)
    (m : ℕ) :
    ContinuousOn (fun p : E × V => iteratedFDeriv ℝ m (f p.1) p.2)
      (K ×ˢ sphere (0 : V) 1) := by
  obtain ⟨A, ha, hsa, hau⟩ := exists_compact_between (isCompact_sphere _ _) hu hs
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro p
  apply tendsto_of_subseq_tendsto
  intro r hr
  let y (j : ℕ) := (r j).val.1
  let w (j : ℕ) := (r j).val.2
  have hy : Tendsto y atTop (𝓝[K] p.val.1) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hr,
      Eventually.of_forall fun j => (r j).prop.1⟩
  have hw : Tendsto w atTop (𝓝[interior A] p.val.2) := tendsto_nhdsWithin_iff.mpr
    ⟨(continuous_snd.comp continuous_subtypeVal).continuousAt.tendsto.comp hr,
      Eventually.of_forall fun j => hsa (r j).prop.2⟩
  obtain ⟨σ, g, hσ, hg, hlim⟩ := Compactness.smooth_subseq (f := fun j => f (y j))
    hu ha hau (fun j => hd _ (r j).prop.1) (fun l j => hb l _ (r j).prop.1)
  have he : g =ᶠ[𝓝 p.val.2] f p.val.1 := by
    filter_upwards [isOpen_interior.mem_nhds (hsa p.prop.2)] with x hx
    have H := (hlim 0).tendsto_at hx
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
    have hxg : Tendsto (fun j => f (y (σ j)) x) atTop (𝓝 (g x)) := by
      simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ V ℝ).continuous.tendsto _).comp H
    exact tendsto_nhds_unique hxg
      (((hp x (hau (interior_subset hx))) _ p.prop.1).tendsto.comp (hy.comp hσ.tendsto_atTop))
  have hc := (hg.contDiffAt (isOpen_interior.mem_nhds (hsa p.prop.2))).continuousAt_iteratedFDeriv
    (k := m) (by simp)
  have ht := (hlim m).tendsto_comp hc.continuousWithinAt (hw.comp hσ.tendsto_atTop)
  rw [(he.iteratedFDeriv ℝ m).eq_of_nhds] at ht
  exact ⟨σ, ht⟩

namespace Spherical
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

/-- The final convergence argument with the uniform estimates of Lemma 6.5
in a fixed neighborhood of the sphere. The equation for the limit and the
equation after dilation use precisely the same γ. -/
theorem GlobalFlow.convergence_of_estimates (F : GlobalFlow E k φ)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    {U : Set (Ambient n)} {M : ℕ → ℝ}
    (hu : IsOpen U) (hs : sphere (0 : Ambient n) 1 ⊆ U)
    (he : ∀ w ∈ U, ∃ (a : ℝ) (u : Directions n), ∀ y ∈ F.K,
      (F.B y).s w = a * (F.B y).s u.val)
    (hsmooth : ∀ y ∈ F.K, ContDiffOn ℝ ∞ (F.B y).s U)
    (hbound : ∀ m y, y ∈ F.K → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (F.B y).s w‖ ≤ M m) :
    (∀ t, 0 ≤ t → range (fun y => F.X t y - centroid (F.J (F.x t))) =
      range (fun u : Directions n => (F.B (F.z t)).gauss u.val)) ∧
    ∃ y ∈ F.K, centroid (F.J y) = 0 ∧ Tendsto F.z atTop (𝓝 y) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F.B (F.z t)).gauss)
        (iteratedFDeriv ℝ m (F.B y).gauss) atTop (Metric.sphere (0 : Ambient n) 1)) ∧
      ∃ γ : ℝ, 0 < γ ∧
        γ = pairing (area n) (F.S (F.x 0)) (F.P (F.x 0)) /
          pairing (area n) (F.S y) (fun u => φ u.val) ∧
        Prescribed k (F.S y) (fun u => γ * φ u.val) ∧
        Prescribed k (fun u => γ ^ (-(1 : ℝ) / k) * F.S y u) (fun u => φ u.val) := by
  apply F.convergence hk hkn hd
  refine Compactness.continuous_derivatives (f := fun y => (F.B y).s)
    hu hs ?_ hsmooth hbound
  intro w hw
  obtain ⟨a, u, heq⟩ := he w hw
  have hc : Continuous (fun y => a * F.S y u) :=
    continuous_const.mul ((ContinuousMap.evalCLM ℝ u).continuous.comp F.S.continuous)
  exact hc.continuousOn.congr fun y hy => (heq y hy).trans (congrArg (a * ·) (F.values y hy u).symm)

end Spherical
end ChristoffelMinkowski
