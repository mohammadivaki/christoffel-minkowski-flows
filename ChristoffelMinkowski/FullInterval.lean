module

public import ChristoffelMinkowski.FiniteInterval
public import ChristoffelMinkowski.FullIntervalRound
public import ChristoffelMinkowski.StrictInitial
public import ChristoffelMinkowski.ShortExistence

/-!
# Lemmas 6.1 and 6.2

The constants are chosen before the final time, the starting time of
the radial parametrization and its center. The estimates hold for
every center satisfying the hypothesis of Lemma 5.1. On a given
global solution one can take the entire interval [a,a + P.duration).
For a solution on [0,T) one takes its intersection with [0,T).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

/-- The estimates hold on every time interval of existence.
The proof precedes the continuation argument in Proposition 6.3. -/
theorem from_initial {X : C(Directions n, Ambient n)} (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hx : StrictInitial X) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
    ∀ T > 0, ∀ W : ℝ → Slice n, (W 0).X = X → SolvesOn k φ W 0 T →
      FiniteInterval k φ P W T α C := by
  exact finite_from_initial hk hkn hd hx

end ChristoffelMinkowski.Spherical.FullInterval

namespace ChristoffelMinkowski.Spherical

open Continuation Continuation.Radial FullInterval

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {X : C(Directions n, Ambient n)}

/-- Both lemmas on the complete intervals of Lemma 5.1, starting at
any nonnegative time and using any admissible center. -/
theorem full_intervals (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
      (∀ a, 0 ≤ a → ∃ z, closedBall z (4 * P.δ) ⊆ body (W a)) ∧
      (∀ t, 0 ≤ t → |mu k φ W t| ≤ C) ∧
      (∀ t, 0 ≤ t → ∀ s, 0 ≤ s → dist (mu k φ W t) (mu k φ W s) ≤ C * |t-s| ^ (α/2)) ∧
      ∀ a, 0 ≤ a → ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
        (∀ t ∈ Ico a (a + P.duration), closedBall z (2 * P.δ) ⊆ body (W t)) ∧
        ∃ h : ∀ t ∈ Ico a (a + P.duration), Regular W z t,
          (graph h).radiiBound P.δ P.D ∧ (graph h).RadiallyConstant ∧ (graph h).Evolves k φ ∧
          Speeds k φ (graph h) α C ∧ Derivatives (graph h) α C ∧ Intrinsic (graph h) α C := by
  obtain ⟨P,α,hα,C,hC,g⟩ := FullInterval.global hk hkn hd hw
  refine ⟨P,α,hα,C,hC,g.centers,g.multiplier,g.holder,fun a ha z hz => ?_⟩
  have hb := g.ball a ha z hz
  have h t (ht : t ∈ Ico a (a + P.duration)) :=
    regular_of_ball (hw t (ha.trans ht.1)) P.radius_pos (hb t ht)
  obtain ⟨hr,hf,hρ⟩ := g.chart a ha z hz h
  have hn := radiallyConstant h
  exact ⟨hb,h,hr,hn,evolves h (fun t ht => hw t (ha.trans ht.1)),hf,hρ,hρ.intrinsic hn hα⟩

/-- Lemma 6.1 in the radial coordinates of the proof in Section 6.
The exponent and bounds work for all final times and all the radial graphs. -/
theorem lemma_6_1 (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial X) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
    ∀ T > 0, ∀ W : ℝ → Slice n, (W 0).X = X → SolvesOn k φ W 0 T →
      (∀ a ∈ Ico 0 T, ∃ z, closedBall z (4 * P.δ) ⊆ body (W a)) ∧
      ∀ a ∈ Ico 0 T, ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
        (∀ t ∈ times P a T, closedBall z (2 * P.δ) ⊆ body (W t)) ∧
        ∃ h : ∀ t ∈ times P a T, Regular W z t,
          (∀ t ∈ times P a T, ∀ y, |(graph h).F k t y| ≤ C ∧ |(graph h).net k φ t y| ≤ C) ∧
          Parabolic (times P a T) α C ((graph h).F k) ∧
          Parabolic (times P a T) α C ((graph h).net k φ) := by
  obtain ⟨P,α,hα,C,hC,h⟩ := from_initial hk hkn hd hx
  refine ⟨P,α,hα,C,hC,fun T hT V h₀ hv => ?_⟩
  have g := h T hT V h₀ hv
  refine ⟨g.centers,fun a ha z hz => ?_⟩
  obtain ⟨hI,_,_,_,hf,_⟩ := g.chart a ha z hz
  exact ⟨g.ball a ha z hz,hI,hf.bounded,hf.curvature,hf.normal⟩

/-- Lemma 6.2, including the three bounds for the round covariant
derivatives, the full parabolic estimate and the global estimate on
the multiplier. The radius is the canonical one constant on rays. -/
theorem lemma_6_2 (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial X) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
    ∀ T > 0, ∀ W : ℝ → Slice n, (W 0).X = X → SolvesOn k φ W 0 T →
      (∀ a ∈ Ico 0 T, ∃ z, closedBall z (4 * P.δ) ⊆ body (W a)) ∧
      (∀ t ∈ Ico 0 T, |mu k φ W t| ≤ C) ∧
      (∀ t ∈ Ico 0 T, ∀ s ∈ Ico 0 T,
        dist (mu k φ W t) (mu k φ W s) ≤ C * |t-s| ^ (α/2)) ∧
      ∀ a ∈ Ico 0 T, ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
        (∀ t ∈ times P a T, closedBall z (2 * P.δ) ⊆ body (W t)) ∧
        ∃ h : ∀ t ∈ times P a T, Regular W z t,
          (graph h).radiiBound P.δ P.D ∧ (graph h).RadiallyConstant ∧ (graph h).Evolves k φ ∧
          UniformJets (graph h) (times P a T) 2 C ∧ Spatial (times P a T) α C ((graph h).jet 2) ∧
          Temporal (times P a T) ((1+α)/2) C ((graph h).jet 1) ∧
          Temporal (times P a T) (α/2) C ((graph h).jet 2) ∧
          (∀ t ∈ times P a T, ∀ y : Directions n,
            |deriv (fun r => radius W z r y.val) t| ≤ C) ∧
          Parabolic (times P a T) α C (fun t y => deriv (fun r => radius W z r y.val) t) ∧
          Intrinsic (graph h) α C := by
  obtain ⟨P,α,hα,C,hC,h⟩ := from_initial hk hkn hd hx
  refine ⟨P,α,hα,C,hC,fun T hT V h₀ hv => ?_⟩
  have g := h T hT V h₀ hv
  refine ⟨g.centers,g.multiplier,g.holder,fun a ha z hz => ?_⟩
  obtain ⟨hI,hr,hn,he,_,hρ⟩ := g.chart a ha z hz
  exact ⟨g.ball a ha z hz,hI,hr,hn,he,hρ.jets,hρ.spatial,hρ.gradient,hρ.hessian,
    hρ.bounded,hρ.rate,hρ.intrinsic hn hα⟩

end ChristoffelMinkowski.Spherical

