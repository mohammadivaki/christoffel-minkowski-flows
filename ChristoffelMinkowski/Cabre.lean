module

public import ChristoffelMinkowski.CabreRadial
public import ChristoffelMinkowski.Segments

/-!
# Lemma 6.2 from the speed estimate of Lemma 6.1

The spatial estimate uses the supporting planes of the curvature
operator. The difference quotients along the segment of shape
operators then yield the two time estimates. All three estimates
precede the lower speed bound in Lemma 6.4.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {z : Ambient n}
    {P : Continuation.Bounds} {I J : Set ℝ} {U C K β a T : ℝ}

/-- Spatial regularity with one exponent and one bound for all admissible
centers and times. The data are the speed estimate and the order two bound. -/
theorem spatial_estimate (hk : 0 < k) (hkn : k ≤ n) (P : Continuation.Bounds)
    (hβ : β ∈ Ioo (0:ℝ) 1) (C : ℝ) (hK : 0 ≤ K) :
    ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧ ∃ S : ℝ, 0 ≤ S ∧
    ∀ {φ : Ambient n → ℝ} {W : ℝ → Slice n} {I J : Set ℝ} {z : Ambient n} {U : ℝ},
      Data k φ P W J U → I ⊆ J → (∀ t ∈ I, closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ t ∈ I, Regular W z t, UniformJets (graph h) I 2 C →
      Spatial I β K ((graph h).F k) → Spatial I α S ((graph h).jet 2) := by
  obtain ⟨α,hα,hαβ,he⟩ := Annular.estimate hk hkn P hβ
  obtain ⟨S,hS,hsp⟩ := he C K hK
  refine ⟨α,hα,hαβ,S,hS,?_⟩
  intro φ W I J z U d hi hz h
  exact hsp h (fun t ht => geometry_of_data d (hi ht) (hz t ht) (h t ht))

/-- The only remaining input on a half-open interval is the higher order
estimate under compact curvature bounds. -/
theorem finite_of_speed (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Data k φ P W (Ico 0 T) U) (ha : a ∈ Ioo 0 T)
    (hz : ∀ t ∈ Ico a T, closedBall z (2 * P.δ) ⊆ body (W t))
    (h : ∀ t ∈ Ico a T, Regular W z t) (hj : UniformJets (graph h) (Ico a T) 2 C)
    (hβ : β ∈ Ioo (0:ℝ) 1) (hK : 0 ≤ K) (hf : Parabolic (Ico a T) β K ((graph h).F k))
    (hb : ∀ α ∈ Ioo (0:ℝ) 1, ∀ B : ℝ, C ≤ B → 0 < B → Bootstrap k φ (graph h) α B) :
    ∃ E : ChartEstimates k φ P U (graph h), C ≤ E.B := by
  obtain ⟨α,hα,hαβ,S,hS,hs⟩ := spatial_estimate hk hkn P hβ C hK
  exact finite_estimates hk hkn hd d ha hz h hj hK hf hα hαβ hS
    (hs d (Ico_subset_Ico_left ha.1.le) hz h hj hf.1) (hb α hα)

/-- Uniform chart estimates on later windows. -/
theorem windows_of_speed (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Data k φ P W (Ici 0) U) (C : ℝ) (hβ : β ∈ Ioo (0:ℝ) 1) (hK : 0 ≤ K) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ B : ℝ, C ≤ B ∧ 0 < B ∧ ∀ a, 0 ≤ a → ∀ z,
      (∀ t ∈ Ico a (a + P.duration), closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ t ∈ window P a, Regular W z t,
      UniformJets (graph h) (window P a) 2 C → Parabolic (window P a) β K ((graph h).F k) →
      ∃ E : ChartEstimates k φ P U (graph h), E.α = α ∧ E.B = B := by
  obtain ⟨α,hα,hαβ,S,hS,hs⟩ := spatial_estimate hk hkn P hβ C hK
  obtain ⟨B,hB,hB',he⟩ := window_estimates hk hkn hd d C hα hαβ hK hS
  refine ⟨α,hα,B,hB,hB',?_⟩
  intro a ha z hz h hj hf
  have hh : a ≤ start P a := by
    unfold start
    split <;> linarith [P.duration_pos]
  have hi : window P a ⊆ Ico a (a + P.duration) := Ico_subset_Ico_left hh
  have hi' : window P a ⊆ Ici 0 := fun _ h => ha.trans (hi h).1
  exact he a ha z hz h hj hf (hs d hi' (fun t ht => hz t (hi ht)) h hj hf.1)

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
