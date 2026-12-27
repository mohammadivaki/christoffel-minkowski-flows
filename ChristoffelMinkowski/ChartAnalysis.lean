module

public import ChristoffelMinkowski.SpeedEstimate
public import ChristoffelMinkowski.LiebermanProof
public import ChristoffelMinkowski.SchauderRadial

/-!
# Application of the local estimates in Section 6

The radial parametrization, the time equation, the order two bound and
the zeroth order bounds precede the interior estimates.
The constants used for the interior estimates are independent of the
starting time of the window.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {U : ℝ}
    {P : Continuation.Bounds} {Z : Slice n}

/-- The constants for the zeroth order estimates can be used as soon as
they have been established by Lemmas 4.2 and 4.3. -/
structure ChartTheory (k : ℕ) (φ : Ambient n → ℝ) (Z : Slice n)
    (P : Continuation.Bounds) : Prop where
  charts : ∀ T : ℝ, 0 < T → ∀ W, W 0 = Z → SolvesOn k φ W 0 T →
    ∀ a ∈ Ioo 0 T, T ≤ a + P.duration → ∀ z, (∀ t ∈ Ico a T,
      closedBall z (2 * P.δ) ⊆ body (W t)) →
    ∀ U, (∀ t ∈ Ico 0 T, ∀ y, speedF k W t y ≤ U) →
      ∃ G : Graph W z (Ico a T), Nonempty (Estimates k φ P U G)
  uniform : ∀ W, W 0 = Z → (∀ t, 0 ≤ t → SolvesAt k φ W t) → CoordinateEstimates k φ P W


theorem chart_theory (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha' : AnisotropyBounds k φ P.G P.H) : ChartTheory k φ Z P := by
  have hp : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  constructor
  · intro T _ W h₀ hw a ha _ z hz U hu
    have d := Radial.data_of_size hkn hp hb h₀ (fun t h => ⟨T,hw,h⟩) hu
    have hi : Ico a T ⊆ Ico 0 T := Ico_subset_Ico_left ha.1.le
    have h t (h : t ∈ Ico a T) :=
      Radial.regular_of_ball (hw t (hi h)) P.radius_pos (hz t h)
    obtain ⟨C,hC⟩ := d.estimates hk hkn hd
    obtain ⟨hj, _, he'⟩ := hC _ hi (convex_Ico _ _) z hz h
    obtain ⟨β,hβ,K,hK,hf⟩ := Radial.finite_speed_holder hk hkn hd hb ha' h₀ hw ha hu
    obtain ⟨E,hE⟩ := Radial.BellmanChart.finite_of_speed hk hkn hd d ha hz h hj hβ hK (hf z hz h)
      (fun _ hα _ _ hB => Radial.Expansion.finite hk hkn hd d ha hz h hj hα hB)
    obtain ⟨E',_,_⟩ := he' E hE
    exact ⟨_,⟨E'⟩⟩
  · intro W h₀ hw
    refine ⟨ChristoffelMinkowski.Parabolic.local_estimates hk hkn hd hb ha' h₀ hw, ?_⟩
    intro U hU hu
    have d : Radial.Data k φ P W (Ici 0) U := Radial.data_of_size hkn hp hb h₀
      (fun t h => ⟨t+1, fun s hs => hw s hs.1, h, lt_add_of_pos_right _ zero_lt_one⟩) hu
    obtain ⟨C,hC⟩ := d.estimates hk hkn hd
    obtain ⟨β,hβ,K,hK,hf⟩ := Radial.uniform_speed_holder hk hkn hd hb ha' h₀ hw hU hu
    obtain ⟨α,hα,B,hB,hB',H'⟩ := Radial.BellmanChart.windows_of_speed hk hkn hd d C hβ hK
    have hstep := Radial.Expansion.windows hk hkn hd d hα hB'
    refine ⟨⟨α, B, C, ?_, hstep⟩⟩
    intro a ha z hz
    have hi : window P a ⊆ Ico a (a + P.duration) := by
      apply Ico_subset_Ico_left
      unfold start
      split
      · exact le_of_eq (by assumption)
      · exact le_add_of_nonneg_right (div_nonneg P.duration_pos.le (by norm_num))
    have hj : window P a ⊆ Ici 0 := fun _ h => ha.trans (hi h).1
    have h t (ht : t ∈ window P a) :=
      Radial.regular_of_ball (hw t (hj ht)) P.radius_pos (hz t (hi ht))
    obtain ⟨hjets, _, he'⟩ := hC _ hj (convex_Ico _ _) z (fun t ht => hz t (hi ht)) h
    obtain ⟨E,hα',hE⟩ := H' a ha z hz h hjets (hf a ha z hz h)
    obtain ⟨E',h₁,h₂⟩ := he' E (hB.trans_eq hE.symm)
    exact ⟨_,E',h₁.trans hα',h₂.trans hE,Radial.radiallyConstant h,hjets⟩

end ChristoffelMinkowski.Spherical
