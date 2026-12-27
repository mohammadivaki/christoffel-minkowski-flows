module

public import ChristoffelMinkowski.SegmentsChart

/-!
# Lemma 6.2 on finite intervals and on all later windows

The time estimates follow from the spatial estimate of part (i) by integrating along the segment of shape operators and applying Andrews' estimates to the difference quotients. The exponents and bounds are uniform on the later windows. The estimates of higher order on an individual window use only compactness.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching Regularity

variable {n k : ℕ} {a b : Mat n} {l L U M K C H B ε τ : ℝ} {V dV : ℝ → ℝ}

variable {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {y : Directions n} {P : Continuation.Bounds} {e : Basis n} {I J : Set ℝ} {S R : ℝ}

variable {α β a₀ T : ℝ}

theorem finite_estimates (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Data k φ P W (Ico 0 T) U) (ha : a₀ ∈ Ioo 0 T)
    (hz : ∀ t ∈ Ico a₀ T, closedBall z (2 * P.δ) ⊆ body (W t))
    (h : ∀ t ∈ Ico a₀ T, Regular W z t) (hj : UniformJets (graph h) (Ico a₀ T) 2 C)
    (hK : 0 ≤ K) (hf : Parabolic (Ico a₀ T) β K ((graph h).F k))
    (hα : α ∈ Ioo (0:ℝ) 1) (hαβ : α ≤ β) (hS : 0 ≤ S)
    (hsp : Spatial (Ico a₀ T) α S ((graph h).jet 2))
    (hb : ∀ B : ℝ, C ≤ B → 0 < B → Bootstrap k φ (graph h) α B) :
    ∃ E : ChartEstimates k φ P U (graph h), C ≤ E.B := by
  obtain ⟨B,hB,hB',hE⟩ := estimates_of_spatial hk hkn hd P C U hα hαβ hK hS
  obtain ⟨E,_,he⟩ := hE d (Ico_subset_Ico_left ha.1.le) (nonempty_Ico.mpr ha.2)
    (convex_Ico _ _) hz h hj hf hsp (hb B hB hB')
  exact ⟨E,hB.trans_eq he.symm⟩

theorem window_estimates (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Data k φ P W (Ici 0) U) (C : ℝ)
    (hα : α ∈ Ioo (0:ℝ) 1) (hαβ : α ≤ β) (hK : 0 ≤ K) (hS : 0 ≤ S) :
    ∃ B : ℝ, C ≤ B ∧ 0 < B ∧ ∀ a, 0 ≤ a → ∀ z, (∀ t ∈ Ico a (a + P.duration),
      closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ t ∈ window P a, Regular W z t,
      UniformJets (graph h) (window P a) 2 C → Parabolic (window P a) β K ((graph h).F k) →
      Spatial (window P a) α S ((graph h).jet 2) →
      ∃ E : ChartEstimates k φ P U (graph h), E.α = α ∧ E.B = B := by
  obtain ⟨B,hB,hB',hE⟩ := estimates_of_spatial hk hkn hd P C U hα hαβ hK hS
  refine ⟨B,hB,hB',?_⟩
  intro a ha z hz h hj hf hsp
  have hh : start P a ∈ Ico a (a + P.duration) := by
    unfold start
    split <;> constructor <;> linarith [P.duration_pos]
  have hi : window P a ⊆ Ico a (a + P.duration) := Ico_subset_Ico_left hh.1
  have hi' : window P a ⊆ Ici 0 := fun _ h => ha.trans (hi h).1
  have hI : (window P a).Nonempty := nonempty_Ico.mpr hh.2
  have hz' : ∀ t ∈ window P a, closedBall z (2 * P.δ) ⊆ body (W t) :=
    fun t ht => hz t (hi ht)
  have hw : ∀ t ∈ Icc a (a + P.duration), SolvesAt k φ W t :=
    fun t ht => d.solves t (ha.trans ht.1)
  exact hE d hi' hI (convex_Ico _ _) hz' h hj hf hsp
    (compact_bootstrap isCompact_Icc hw (hi.trans Ico_subset_Icc_self) hz' h α B)

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
