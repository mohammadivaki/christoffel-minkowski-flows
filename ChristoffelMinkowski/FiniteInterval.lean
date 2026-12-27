module

public import ChristoffelMinkowski.FiniteIntervalCharts

/-!
# Lemmas 6.1 and 6.2 from the finite time estimates

The constants are chosen using the initial embedding and the
equation. Uniqueness transfers the estimates to every solution with
that embedding on its actual time interval. No extension through the
upper endpoint is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

/-- The extension to negative time need not be the same. Equation
(6.1) identifies the time derivatives of both radii at zero. -/
theorem FiniteInterval.congr (g : FiniteInterval k φ P W T α C)
    (hv : SolvesOn k φ V 0 T) (he : EqOn V W (Ico 0 T)) :
    FiniteInterval k φ P V T α C := by
  have hb (a) (ha : a ∈ Ico 0 T) (z) (hz : closedBall z (4 * P.δ) ⊆ body (V a)) :
      ∀ t ∈ times P a T, closedBall z (2 * P.δ) ⊆ body (V t) := by
    rw [he ha] at hz
    intro t ht
    rw [he (times_subset ha ht)]
    exact g.ball a ha z hz t ht
  refine ⟨?_,hb,?_,?_,?_⟩
  · intro a ha
    rw [he ha]
    exact g.centers a ha
  · intro a ha z hz
    have h' t (ht : t ∈ times P a T) :=
      regular_of_ball (hv t (times_subset ha ht)) P.radius_pos (hb a ha z hz t ht)
    have hV := evolves h' (fun t ht => hv t (times_subset ha ht))
    rw [he ha] at hz
    obtain ⟨h,hr,_,hW,hf,hρ⟩ := g.chart a ha z hz
    obtain ⟨hr',hf',hρ'⟩ := compare Subset.rfl (he.mono (times_subset ha)) h h' hW hV hr hf hρ
    exact ⟨h',hr',radiallyConstant h',hV,hf',hρ'⟩
  · intro t ht
    rw [mu,he ht]
    exact g.multiplier t ht
  · intro t ht s hs
    rw [mu,mu,he ht,he hs]
    exact g.holder t ht s hs

/-- Uniform a priori estimates on all finite existence intervals,
including the first time of every admissible radial chart. -/
theorem finite_from_initial {X : C(Directions n, Ambient n)} (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hx : StrictInitial X) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
    ∀ T > 0, ∀ W : ℝ → Slice n, (W 0).X = X → SolvesOn k φ W 0 T →
      FiniteInterval k φ P W T α C := by
  obtain ⟨W,P,U,b,h⟩ := finite_motion hk hkn hd hx
  obtain ⟨α,hα,C,hC,hb⟩ := b.intervals hk hkn hd
  refine ⟨P,α,hα,C,hC,fun T hT V h₀ hv => ?_⟩
  obtain ⟨hw,he⟩ := h T hT V h₀ hv
  exact (hb hw).congr hv he

end ChristoffelMinkowski.Spherical.FullInterval
