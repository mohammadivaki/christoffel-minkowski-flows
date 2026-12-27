module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Smooth limits of compositions on compact sets

We use the formula of Faà di Bruno at moving base points. Each term
is continuous in the two finite families of derivatives. Compactness
of the source then yields uniform convergence.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Spherical
namespace Composition

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {ι α : Type*} {l : Filter ι} {p : Filter α}

theorem taylor_limit {P : ι → FormalMultilinearSeries ℝ E F}
    {Q : ι → FormalMultilinearSeries ℝ F G} {P₀ : FormalMultilinearSeries ℝ E F}
    {Q₀ : FormalMultilinearSeries ℝ F G}
    (hP : ∀ j, Tendsto (fun z => P z j) l (𝓝 (P₀ j)))
    (hQ : ∀ j, Tendsto (fun z => Q z j) l (𝓝 (Q₀ j))) (m : ℕ) :
    Tendsto (fun z => (Q z).taylorComp (P z) m) l (𝓝 (Q₀.taylorComp P₀ m)) := by
  apply tendsto_finsetSum
  intro c _
  let B := c.compAlongOrderedFinpartitionL ℝ E F G
  have ht : Tendsto (fun z => (Q z c.length,fun i => P z (c.partSize i))) l
      (𝓝 (Q₀ c.length,fun i => P₀ (c.partSize i))) :=
    (hQ _).prodMk_nhds (tendsto_pi_nhds.mpr fun i => hP _)
  exact (B.continuous_uncurry_of_multilinear.tendsto _).comp ht

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem at_moving_point {f : ι → E → F} {f₀ : E → F} {K : Set E} {t : α → ι}
    {y : α → E} {x : E} (h : TendstoUniformlyOn f f₀ l K) (hc : ContinuousAt f₀ x)
    (ht : Tendsto t p l) (hy : Tendsto y p (𝓝[K] x)) :
    Tendsto (fun z => f (t z) (y z)) p (𝓝 (f₀ x)) := by
  have hf : TendstoUniformlyOn (fun z => f (t z)) f₀ p K :=
    fun u hu => ht.eventually (h u hu)
  exact hf.tendsto_comp hc.continuousWithinAt hy

theorem jets_at_moving_point {f : ι → E → F} {f₀ : E → F} {K : Set E} {t : α → ι}
    {y : α → E} {x : E}
    (h : ∀ j : ℕ, TendstoUniformlyOn (fun r => iteratedFDeriv ℝ j (f r))
      (iteratedFDeriv ℝ j f₀) l K)
    (hc : ContDiffAt ℝ ∞ f₀ x) (ht : Tendsto t p l) (hy : Tendsto y p (𝓝[K] x))
    (j : ℕ) : Tendsto (fun z => ftaylorSeries ℝ (f (t z)) (y z) j) p
      (𝓝 (ftaylorSeries ℝ f₀ x j)) :=
  at_moving_point (f := fun r => iteratedFDeriv ℝ j (f r)) (h j)
    (hc.continuousAt_iteratedFDeriv (by simp)) ht hy

theorem uniform_comp {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G}
    {K : Set E} {S : Set F} (hK : IsCompact K)
    (hf₀ : ∀ x ∈ K, ContDiffAt ℝ ∞ f₀ x) (hg₀ : ∀ y ∈ S, ContDiffAt ℝ ∞ g₀ y)
    (hi : MapsTo f₀ K S)
    (hc : ∀ᶠ t in l, ∀ x ∈ K, ContDiffAt ℝ ∞ (f t) x ∧ f t x ∈ S ∧
      ContDiffAt ℝ ∞ (g t) (f t x))
    (hf : ∀ j : ℕ, TendstoUniformlyOn (fun r => iteratedFDeriv ℝ j (f r))
      (iteratedFDeriv ℝ j f₀) l K)
    (hg : ∀ j : ℕ, TendstoUniformlyOn (fun r => iteratedFDeriv ℝ j (g r))
      (iteratedFDeriv ℝ j g₀) l S)
    (m : ℕ) : TendstoUniformlyOn (fun r => iteratedFDeriv ℝ m (g r ∘ f r))
      (iteratedFDeriv ℝ m (g₀ ∘ f₀)) l K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  let L := l ×ˢ 𝓝[K] x
  have ht : Tendsto Prod.fst L l := tendsto_fst
  have hy : Tendsto Prod.snd L (𝓝[K] x) := tendsto_snd
  have h₁ := hf₀ x hx
  have h₂ := hg₀ _ (hi hx)
  have he : ∀ᶠ z : ι × E in L, ContDiffAt ℝ ∞ (f z.1) z.2 ∧ f z.1 z.2 ∈ S ∧
      ContDiffAt ℝ ∞ (g z.1) (f z.1 z.2) := by
    filter_upwards [ht.eventually hc,hy.eventually eventually_mem_nhdsWithin] with z hz hz'
    exact hz _ hz'
  have hu : Tendsto (fun z : ι × E => f z.1 z.2) L (𝓝[S] (f₀ x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,he.mono fun _ hz => hz.2.1⟩
    have hu₀ := at_moving_point (f := fun r => iteratedFDeriv ℝ 0 (f r)) (hf 0)
      (h₁.continuousAt_iteratedFDeriv (by simp)) ht hy
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at hu₀
    simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp hu₀
  have h₃ : Tendsto (fun z : ι × E => iteratedFDeriv ℝ m (g z.1 ∘ f z.1) z.2) L
      (𝓝 (iteratedFDeriv ℝ m (g₀ ∘ f₀) x)) := by
    rw [iteratedFDeriv_comp h₂ h₁ (by simp)]
    apply (taylor_limit (jets_at_moving_point hf h₁ ht hy)
      (jets_at_moving_point hg h₂ ht hu) m).congr'
    exact he.mono fun _ hz => (iteratedFDeriv_comp hz.2.2 hz.1 (by simp)).symm
  have h₄ := (h₂.comp x h₁).continuousAt_iteratedFDeriv (k := m) (by simp)
  exact ((h₄.tendsto.comp (hy.mono_right nhdsWithin_le_nhds)).prodMk_nhds h₃).mono_right
    (nhds_le_uniformity _)

end Composition

end ChristoffelMinkowski.Spherical
