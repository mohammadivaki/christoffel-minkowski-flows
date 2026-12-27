module

public import ChristoffelMinkowski.FullIntervalEstimates

/-!
# Restriction to an arbitrary half-open time interval

Uniqueness identifies the given solution with the global one for as
long as both exist. The spatial derivatives of the radius depend on a
single slice. For the time derivative we use (6.1), including at zero,
so that no identification of the extensions to negative times is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

theorem compare (hi : I ⊆ J) (he : EqOn V W I)
    (h : ∀ t ∈ J, Regular W z t) (h' : ∀ t ∈ I, Regular V z t)
    (hw : (graph h).Evolves k φ) (hv : (graph h').Evolves k φ)
    (hr : (graph h).radiiBound P.δ P.D)
    (hf : Speeds k φ (graph h) α C) (hρ : Derivatives (graph h) α C) :
    (graph h').radiiBound P.δ P.D ∧ Speeds k φ (graph h') α C ∧
      Derivatives (graph h') α C := by
  have hl (t : ℝ) (ht : t ∈ I) : label V z t = label W z t := by
    funext y
    simp only [label,he ht]
  have hr' (t : ℝ) (ht : t ∈ I) : (graph h').ρ t = (graph h).ρ t := by
    funext x
    simp only [graph,radius,hl t ht,he ht]
  have hj (m : ℕ) (t : ℝ) (ht : t ∈ I) : (graph h').jet m t = (graph h).jet m t := by
    funext y
    rw [Graph.jet,hr' t ht,Graph.jet]
  have hF (t : ℝ) (ht : t ∈ I) : (graph h').F k t = (graph h).F k t := by
    funext y
    simp only [Graph.F,graph,speedF,hl t ht,he ht]
  have hn (t : ℝ) (ht : t ∈ I) : (graph h').net k φ t = (graph h).net k φ t := by
    funext y
    rw [Graph.net,Graph.net,hF t ht]
    simp only [mu,Graph.f,graph,he ht,hl t ht]
  have hd (t : ℝ) (ht : t ∈ I) (y : Directions n) :
      deriv (fun s => (graph h').ρ s y.val) t = deriv (fun s => (graph h).ρ s y.val) t := by
    rw [(hv t ht y).deriv,(hw t (hi ht) y).deriv,hn t ht]
    simp only [graph,factor,hl t ht,he ht]
  refine ⟨?_,⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩⟩
  · intro t ht y
    rw [hr' t ht]
    exact hr t (hi ht) y
  · intro t ht y
    rw [hF t ht,hn t ht]
    exact hf.bounded t (hi ht) y
  · intro t ht x y
    rw [hF t ht]
    exact hf.curvature.1 t (hi ht) x y
  · intro t ht r hr x
    rw [hF t ht,hF r hr]
    exact hf.curvature.2 t (hi ht) r (hi hr) x
  · intro t ht x y
    rw [hn t ht]
    exact hf.normal.1 t (hi ht) x y
  · intro t ht r hr x
    rw [hn t ht,hn r hr]
    exact hf.normal.2 t (hi ht) r (hi hr) x
  · intro j h' t ht y
    rw [hj j t ht]
    exact hρ.jets j h' t (hi ht) y
  · intro t ht x y
    rw [hj 2 t ht]
    exact hρ.spatial t (hi ht) x y
  · intro t ht r hr x
    rw [hj 1 t ht,hj 1 r hr]
    exact hρ.gradient t (hi ht) r (hi hr) x
  · intro t ht r hr x
    rw [hj 2 t ht,hj 2 r hr]
    exact hρ.hessian t (hi ht) r (hi hr) x
  · intro t ht x
    rw [hd t ht]
    exact hρ.bounded t (hi ht) x
  · intro t ht x y
    simp only [hd t ht]
    exact hρ.rate.1 t (hi ht) x y
  · intro t ht r hr x
    simp only [hd t ht,hd r hr]
    exact hρ.rate.2 t (hi ht) r (hi hr) x

/-- The interval Iₐ in the statement of Lemma 6.2. -/
def times (P : Continuation.Bounds) (a T : ℝ) := Ico a (min (a + P.duration) T)

/-- The bounds include the initial time a for every center z chosen
as in Lemma 5.1. -/
structure FiniteInterval (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds)
    (W : ℝ → Slice n) (T α C : ℝ) : Prop where
  centers : ∀ a ∈ Ico 0 T, ∃ z, closedBall z (4 * P.δ) ⊆ body (W a)
  ball : ∀ a ∈ Ico 0 T, ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
    ∀ t ∈ times P a T, closedBall z (2 * P.δ) ⊆ body (W t)
  chart : ∀ a ∈ Ico 0 T, ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
    ∃ h : ∀ t ∈ times P a T, Regular W z t,
      (graph h).radiiBound P.δ P.D ∧ (graph h).RadiallyConstant ∧ (graph h).Evolves k φ ∧
      Speeds k φ (graph h) α C ∧ Derivatives (graph h) α C
  multiplier : ∀ t ∈ Ico 0 T, |mu k φ W t| ≤ C
  holder : ∀ t ∈ Ico 0 T, ∀ s ∈ Ico 0 T,
    dist (mu k φ W t) (mu k φ W s) ≤ C * |t-s| ^ (α/2)

/-- The constants obtained for the global motion work for every
solution from the same initial embedding, on its entire lifetime. -/
theorem Global.restrict (g : Global k φ P W α C)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (hv : SolvesOn k φ V 0 T) (he : EqOn V W (Ico 0 T)) :
    FiniteInterval k φ P V T α C := by
  have hi {a : ℝ} (ha : a ∈ Ico 0 T) : times P a T ⊆ Ico 0 T :=
    fun _ h => ⟨ha.1.trans h.1,(lt_min_iff.mp h.2).2⟩
  have hj {a : ℝ} : times P a T ⊆ Ico a (a + P.duration) :=
    fun _ h => ⟨h.1,(lt_min_iff.mp h.2).1⟩
  have hb (a) (ha : a ∈ Ico 0 T) (z) (hz : closedBall z (4 * P.δ) ⊆ body (V a)) :
      ∀ t ∈ times P a T, closedBall z (2 * P.δ) ⊆ body (V t) := by
    rw [he ha] at hz
    intro t ht
    rw [he (hi ha ht)]
    exact g.ball a ha.1 z hz t (hj ht)
  refine ⟨?_,hb,?_,?_,?_⟩
  · intro a ha
    rw [he ha]
    exact g.centers a ha.1
  · intro a ha z hz
    have h' t (ht : t ∈ times P a T) :=
      regular_of_ball (hv t (hi ha ht)) P.radius_pos (hb a ha z hz t ht)
    have hV := evolves h' (fun t ht => hv t (hi ha ht))
    rw [he ha] at hz
    have h t (ht : t ∈ Ico a (a + P.duration)) :=
      regular_of_ball (hw t (ha.1.trans ht.1)) P.radius_pos (g.ball a ha.1 z hz t ht)
    have hW := evolves h (fun t ht => hw t (ha.1.trans ht.1))
    obtain ⟨hr,hf,hρ⟩ := g.chart a ha.1 z hz h
    obtain ⟨hr',hf',hρ'⟩ := compare hj (he.mono (hi ha)) h h' hW hV hr hf hρ
    exact ⟨h',hr',radiallyConstant h',hV,hf',hρ'⟩
  · intro t ht
    rw [mu,he ht]
    exact g.multiplier t ht.1
  · intro t ht s hs
    rw [mu,mu,he ht,he hs]
    exact g.holder t ht.1 s hs.1

theorem restrictions (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
      Global k φ P W α C ∧ ∀ T > 0, ∀ V, (V 0).X = (W 0).X → SolvesOn k φ V 0 T →
        FiniteInterval k φ P V T α C := by
  obtain ⟨P,α,hα,C,hC,h⟩ := global hk hkn hd hw
  refine ⟨P,α,hα,C,hC,h,fun T hT V h₀ hv => h.restrict hw hv ?_⟩
  exact flow_uniqueness hk hkn hd 0 T hT V W h₀ hv (fun t ht => hw t ht.1)

end ChristoffelMinkowski.Spherical.FullInterval

