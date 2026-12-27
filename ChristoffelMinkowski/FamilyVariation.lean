module

public import ChristoffelMinkowski.SupportModel
public import ChristoffelMinkowski.FamilyDensity

/-!
# Continuity of families of supports and of the density variation

Joint smoothness gives continuity of the first two spatial derivatives
with respect to all parameters. Restriction to the compact sphere gives
continuity in the uniform norm for each of the three coordinates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Spherical.Space

variable {n : ℕ} {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {K : Set D} {s : D → Space n}

private theorem continuousOn_coordinate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : D → Ambient n → V} {f : D → C(Directions n, V)}
    (he : ∀ q ∈ K, ∀ u : Directions n, f q u = g q u.val)
    (h : ∀ q ∈ K, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (q, u.val)) :
    ContinuousOn f K := by
  apply ContinuousMap.continuousOn_of_continuousOn_uncurry
  have hc : ContinuousOn (fun p : D × Directions n => g p.1 p.2.val) (K ×ˢ univ) := by
    intro p hp
    exact ((h p.1 hp.1 p.2).continuousAt.comp
      (f := fun z : D × Directions n => (z.1, z.2.val))
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousAt).continuousWithinAt
  exact hc.congr (fun p hp => he p.1 hp.1 p.2)

/-- The chosen smooth extension only has to agree with the given supports
for parameters in K. This allows K to include an initial time. -/
theorem continuousOn_of_eq_smooth {g : D → Ambient n → ℝ}
    (he : ∀ q ∈ K, extend (S n (s q)) = g q)
    (h : ∀ q ∈ K, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (q, u.val)) :
    ContinuousOn s K := by
  have h₀ : ContinuousOn (fun q => S n (s q)) K :=
    continuousOn_coordinate (fun q hq u => by rw [← he q hq, extend_dir]) h
  have h₁ : ContinuousOn (fun q => first n (s q)) K :=
    continuousOn_coordinate (g := fun q => fderiv ℝ (g q))
      (fun q hq u => by rw [first_apply, he q hq])
      (fun q hq u => Newton.smooth_spatial_fderiv (h q hq u))
  have h₂ : ContinuousOn (fun q => second n (s q)) K :=
    continuousOn_coordinate (g := fun q => fderiv ℝ (fderiv ℝ (g q)))
      (fun q hq u => by rw [second_apply, he q hq])
      (fun q hq u => Newton.smooth_spatial_fderiv (g := fun q => fderiv ℝ (g q))
        (Newton.smooth_spatial_fderiv (h q hq u)))
  have hc := h₀.prodMk (h₁.prodMk h₂)
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  exact continuous_induced_rng.2 hc

theorem continuousOn_of_smooth
    (hs : ∀ q ∈ K, ∀ u : Directions n, ContDiffAt ℝ ∞
      (fun p : D × Ambient n => extend (S n (s p.1)) p.2) (q, u.val)) :
    ContinuousOn s K :=
  continuousOn_of_eq_smooth (g := fun q => extend (S n (s q))) (fun _ _ => rfl) hs

/-- Evaluate the derivative of the area density along a continuous family
of variations. The resulting density varies continuously in the uniform norm. -/
theorem continuousOn_variation (k : ℕ) {X : Type*} [TopologicalSpace X]
    {s g : X → Space n} {K : Set X} (hs : ContinuousOn s K) (hg : ContinuousOn g K) :
    ContinuousOn (fun q => fderiv ℝ (P n k) (s q) (g q)) K :=
  ((contDiff_P n k).continuous_fderiv_apply (by simp)).comp_continuousOn (hs.prodMk hg)

end ChristoffelMinkowski.Spherical.Space
