module

public import ChristoffelMinkowski.EntropyExistence
public import ChristoffelMinkowski.CenteredConvergence

/-!
# The approximation in Section 7

We apply the strict case only to data satisfying the moment condition.
The interior entropy point is constructed in EntropyExistence.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Approximation Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ}

/-- Lemma 7.1, including the existence of the entropy point and its
continuity at the endpoint in the proof of Corollary 1.2. -/
theorem lemma_7_1 (hk : 0 < k)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (root k φ) r) :
    ∃ z : ℝ → Ambient n, (∀ τ ∈ Icc (0 : ℝ) 1,
      EntropyPoint (area n) k (Homotopy.interpolate (root k φ) τ) (z τ)) ∧
      (∀ τ ∈ Ico (0 : ℝ) 1, ‖z τ‖ ≤ 1 + sSup (range (root k φ)) ∧
        WeakLimit.StrictData (area n) k (Homotopy.extension k φ (τ, z τ))) ∧
      z 1 = 0 ∧ Tendsto z (𝓝 1) (𝓝 0) ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun τ =>
        iteratedFDeriv ℝ m (Homotopy.extension k φ (τ, z τ)))
        (iteratedFDeriv ℝ m φ) (𝓝 1) (sphere (0 : Ambient n) 1) := by
  obtain ⟨z, hz, hz', hdata⟩ := Approximation.lemma_7_1 (area n) hk hc hp hweak
    (interiorMinimizers_root hk hc hp hm hweak)
  have hlim := tendsto_translation (area n) hk hc hp hm
    (entropyContinuity_root (area n) hk hc hp) hz hz'
  have hone := hz 1 (right_mem_Icc.mpr zero_le_one)
  rw [Homotopy.interpolate_one] at hone
  have hc' : Continuous (fun x : Directions n => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hf : Continuous (root k φ) := hc'.rpow_const (fun x => Or.inl (hp x).ne')
  refine ⟨z, hz, hdata, endpoint (area n) hk hf hp hm hone, hlim, ?_⟩
  exact Homotopy.smooth_convergence (φ := φ) hk (fun x hx => hc ⟨x, hx⟩)
    (fun x hx => hp ⟨x, hx⟩) hlim

/-- Restrict the family in Lemma 7.1 to a sequence approaching one from below. -/
theorem strict_parameters (hk : 0 < k)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (root k φ) r) :
    ∃ p : ℕ → ℝ × Ambient n, Tendsto p atTop (𝓝 (1,0)) ∧
      (∀ j, ∀ u, 0 < Homotopy.gap (Homotopy.interpolate (root k φ) (p j).1) (p j).2 u) ∧
      (∀ j, WeakLimit.StrictData (area n) k (Homotopy.extension k φ (p j))) ∧
      WeakLimit.SmoothLimit (fun j => Homotopy.extension k φ (p j)) φ := by
  obtain ⟨z, hz, hdata, _, htz, hlim⟩ := lemma_7_1 hk hc hp hm hweak
  obtain ⟨a, _, ha, hat⟩ := exists_seq_strictMono_tendsto_nhdsWithin (1 : ℝ)
  have ht := hat.mono_right nhdsWithin_le_nhds
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_nhds zero_lt_one))
  let τ := fun j => a (j + N)
  have H (j) : τ j ∈ Ico (0 : ℝ) 1 := ⟨hN _ (Nat.le_add_left _ _), ha _⟩
  have hτ : Tendsto τ atTop (𝓝 1) := ht.comp (tendsto_add_atTop_nat N)
  have hc' : Continuous (fun x : Directions n => φ x.val) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hc x).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hf : Continuous (root k φ) := hc'.rpow_const (fun x => Or.inl (hp x).ne')
  refine ⟨fun j => (τ j,z (τ j)), hτ.prodMk_nhds (htz.comp hτ), ?_,
    fun j => (hdata _ (H j)).2, ?_⟩
  · intro j
    exact (mem_interior_iff (interpolate_continuous hf (τ j))).mp
      (hz _ ⟨(H j).1,(H j).2.le⟩).1
  intro m
  have hd := hlim m
  rw [Metric.tendstoUniformlyOn_iff] at hd ⊢
  intro ε hε
  exact hτ.eventually (hd ε hε)

theorem strict_approximation (hk : 0 < k)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (root k φ) r) :
    ∃ ψ : ℕ → Ambient n → ℝ,
      (∀ j, WeakLimit.StrictData (area n) k (ψ j)) ∧ WeakLimit.SmoothLimit ψ φ := by
  obtain ⟨p, _, _, hd, ht⟩ := strict_parameters hk hc hp hm hweak
  exact ⟨_, hd, ht⟩

end ChristoffelMinkowski.Spherical
