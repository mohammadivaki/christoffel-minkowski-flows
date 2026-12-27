module

public import ChristoffelMinkowski.SegmentsEstimates
public import ChristoffelMinkowski.CenteredGraph

/-!
# Assembly of the estimates on a radial graph

The analytic hypotheses still needed here are the spatial estimate of Lemma 6.2(i) and the higher derivative estimates on a compact curvature range. For a solution smooth past the upper endpoint of the chart, compactness suffices for the latter estimates on that chart.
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

variable {α β : ℝ}

/-- The higher derivative estimates for one graph. The bounds need not be uniform in the center. -/
def Bootstrap (k : ℕ) (φ : Ambient n → ℝ) (G : Graph W z I) (α B : ℝ) : Prop :=
  ∀ K : Set (Fin n → ℝ), IsCompact K → (∀ v ∈ K, ∀ i, 0 < v i) →
    (∀ t ∈ I, ∀ y, (W t).κ y ∈ K) →
    Spatial I α B (G.jet 2) → Temporal I ((1+α)/2) B (G.jet 1) →
    Temporal I (α/2) B (G.jet 2) →
    (∃ D, Parabolic I α D (fun t y => deriv (fun r => G.ρ r y.val) t)) →
    Temporal I (α/2) B (fun t (y : Directions n) => G.ρ t y.val) →
    (∃ M, Temporal I (α/2) M (fun t (_ : Directions n) => mu k φ W t)) →
    ∀ m : ℕ, 2 ≤ m → JetBounds G m → ∃ D : ℝ, ∀ t ∈ I, ∀ y, ‖G.jet (m+1) t y‖ ≤ D

theorem compact_bootstrap (hJ : IsCompact J) (hw : ∀ t ∈ J, SolvesAt k φ W t) (hi : I ⊆ J)
    (hz : ∀ t ∈ I, closedBall z (2 * P.δ) ⊆ body (W t))
    (h : ∀ t ∈ I, Regular W z t) (α B : ℝ) :
    Bootstrap k φ (graph h) α B := by
  intro _ _ _ _ _ _ _ _ _ _ m _ _
  obtain ⟨D,_,hD,_⟩ := compact_jets hJ hw P.radius_pos (m+1)
  exact ⟨D,fun t ht y => hD (z,t,y.val) ⟨hi ht,y.prop,hz t ht⟩⟩

/-- A common bound for all charts with the same spatial Hölder estimates. We use the ellipticity constants of the Bellman extension in the equation for the difference quotients. -/
theorem estimates_of_spatial (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (P : Continuation.Bounds) (C U : ℝ) (hα : α ∈ Ioo (0:ℝ) 1) (hαβ : α ≤ β)
    (hK : 0 ≤ K) (hS : 0 ≤ S) :
    ∃ B : ℝ, C ≤ B ∧ 0 < B ∧ ∀ {W : ℝ → Slice n} {J I : Set ℝ} {z : Ambient n},
      Data k φ P W J U → I ⊆ J → I.Nonempty → Convex ℝ I →
      (∀ t ∈ I, closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ t ∈ I, Regular W z t, UniformJets (graph h) I 2 C →
      Parabolic I β K ((graph h).F k) → Spatial I α S ((graph h).jet 2) →
      Bootstrap k φ (graph h) α B →
      ∃ E : ChartEstimates k φ P U (graph h), E.α = α ∧ E.B = B := by
  obtain ⟨l,L,b⟩ := exists_bounds hk hkn P.eps_pos
  obtain ⟨e,he⟩ := exists_basis n
  obtain ⟨B₀,h₀,hC,hA⟩ := time_from_spatial hk hkn hd b hα hS C
  let B := max B₀ (max K (2*U))
  have hB : B₀ ≤ B := le_max_left _ _
  have hB' := h₀.trans_le hB
  refine ⟨B,hC.trans hB,hB',?_⟩
  intro W J I z d hi hI hconv hz h hj hf hsp hb
  have g (t) (ht : t ∈ I) := geometry_of_data d (hi ht) (hz t ht) (h t ht)
  obtain ⟨hseg,hs,h₁,h₂⟩ := hA h hconv g hj hsp hB he
  let E : ChartEstimates k φ P U (graph h) := {
    α := α
    l := lower P l
    L := upper P L
    B := B
    h := 1/4
    exponent := hα
    ellipticity := lower_pos _ b.lower
    bound_pos := hB'
    step := by norm_num
    χ := map e
    base := map_zero e
    speed_holder := speed_smaller d hi _ hf hα.1.le hαβ hK (le_max_right _ _)
    planes := family hk hkn hI g b he
    admissible := by
      intro t ht y
      rw [family_at hk hkn hI g b he ht]
      exact admissible hk hkn _ b he h ht y
    curvature := by
      intro t ht y
      rw [family_at hk hkn hI g b he ht]
      exact curvature hk hkn _ b he h ht y
    cabre := fun _ t ht _ _ _ => hs t ht
    segments := fun _ => hseg
    andrews := fun _ _ _ => ⟨h₁,h₂⟩
    schauder := hb
  }
  exact ⟨E,rfl,rfl⟩

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
