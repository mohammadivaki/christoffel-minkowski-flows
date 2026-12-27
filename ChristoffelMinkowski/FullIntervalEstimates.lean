module

public import ChristoffelMinkowski.FullIntervalGeometry
import Mathlib.Tactic.Linarith
/-!
# Uniform estimates up to the initial time of each radial graph

The Hölder estimate for F holds on the whole interval of Lemma 5.1.
At each time we apply the spatial estimate for the Bellman extension.
The segment formula for the difference quotients gives the two time
estimates in Lemma 6.2. The change of variables in the multiplier then
gives the estimates for the net speed and the time derivative of ρ.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

/-- The order two estimate and the exponent are independent of both
the center and the starting time. -/
theorem BoundsAlong.estimates (b : BoundsAlong k φ P W U) (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ B > 0, ∀ a, 0 ≤ a → ∀ z,
      closedBall z (4 * P.δ) ⊆ body (W a) →
      ∀ h : ∀ t ∈ Ico a (a + P.duration), Regular W z t,
      UniformJets (graph h) (Ico a (a + P.duration)) 2 B ∧
        ∃ E : Estimates k φ P U (graph h), E.α = α ∧ E.B = B := by
  obtain ⟨C,hC⟩ := b.data.estimates hk hkn hd
  obtain ⟨β,hβ,K,hK,hf⟩ := b.full_speed hk hkn hd
  obtain ⟨α,hα,hαβ,S,hS,hs⟩ := BellmanChart.spatial_estimate hk hkn P hβ C hK
  obtain ⟨B,hB,hB',he⟩ := BellmanChart.estimates_of_spatial hk hkn hd P C U hα hαβ hK hS
  refine ⟨α,hα,B,hB',fun a ha z hz h => ?_⟩
  have hi : Ico a (a + P.duration) ⊆ Ici 0 := fun _ h => ha.trans h.1
  have hI := nonempty_Ico.mpr (lt_add_of_pos_right a P.duration_pos)
  have hc := b.forward hk hkn ha hz
  have hw : ∀ t ∈ Icc a (a + P.duration), SolvesAt k φ W t :=
    fun t ht => b.data.solves t (ha.trans ht.1)
  obtain ⟨hjets,_,hgeom⟩ := hC _ hi (convex_Ico _ _) z hc h
  have hspeed := hf a ha z hz h
  have hsp := hs b.data hi hc h hjets hspeed.1
  have hb := BellmanChart.compact_bootstrap isCompact_Icc hw Ico_subset_Icc_self hc h α B
  obtain ⟨E,hα',hE⟩ := he b.data hi hI (convex_Ico _ _) hc h hjets hspeed hsp hb
  obtain ⟨E',h₁,h₂⟩ := hgeom E (hB.trans_eq hE.symm)
  exact ⟨fun j hj t ht y => (hjets j hj t ht y).trans hB,E',h₁.trans hα',h₂.trans hE⟩

/-- Both the absolute values and the parabolic Hölder seminorms in
Lemma 6.1 are bounded by C. -/
structure Speeds (k : ℕ) (φ : Ambient n → ℝ) (G : Graph W z I) (α C : ℝ) : Prop where
  bounded : ∀ t ∈ I, ∀ y, |G.F k t y| ≤ C ∧ |G.net k φ t y| ≤ C
  curvature : Parabolic I α C (G.F k)
  normal : Parabolic I α C (G.net k φ)

/-- The three estimates of Lemma 6.2 and the full parabolic bound.
The jets are those of the extension constant on positive rays. -/
structure Derivatives (G : Graph W z I) (α C : ℝ) : Prop where
  jets : UniformJets G I 2 C
  spatial : Spatial I α C (G.jet 2)
  gradient : Temporal I ((1+α)/2) C (G.jet 1)
  hessian : Temporal I (α/2) C (G.jet 2)
  bounded : ∀ t ∈ I, ∀ y : Directions n, |deriv (fun r => G.ρ r y.val) t| ≤ C
  rate : Parabolic I α C (fun t y => deriv (fun r => G.ρ r y.val) t)

def muBound (n k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds) (B : ℝ) :=
  (integralBound n B + P.M * integralBound n B) / massBound n k φ B

def netBound (n k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds) (B : ℝ) :=
  P.M * B + B * muBound n k φ P B + B

/-- A common constant for the norms. The final term covers pairs of
times separated by at least the duration of Lemma 5.1. -/
def bound (n k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds) (U α B : ℝ) :=
  max B (max U (max (P.M * B + U) (max (netBound n k φ P B)
    (max (timeBound n P U B (massBound n k φ B)) (max P.M (max (muBound n k φ P B)
      ((P.M + P.M) / (P.duration ^ (α/2)))))))))

theorem bound_spec (n k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds) (U α B : ℝ) :
    let C := bound n k φ P U α B
    B ≤ C ∧ U ≤ C ∧ P.M * B + U ≤ C ∧ netBound n k φ P B ≤ C ∧
    timeBound n P U B (massBound n k φ B) ≤ C ∧ P.M ≤ C ∧ muBound n k φ P B ≤ C ∧
    (P.M + P.M) / (P.duration ^ (α/2)) ≤ C := by
  intro C
  have h : bound n k φ P U α B ≤ C := le_rfl
  unfold bound at h
  simpa only [max_le_iff] using h

theorem chart_bounds {G : Graph W z I} (hk : 0 < k) (hkn : k ≤ n)
    (E : Estimates k φ P U G) (hj : UniformJets G I 2 E.B)
    (hr : G.radiiBound P.δ P.D) (hu : ∀ t ∈ I, ∀ y, G.F k t y ≤ U) :
    let C := bound n k φ P U E.α E.B
    Speeds k φ G E.α C ∧ Derivatives G E.α C ∧
    Temporal I (E.α/2) C (fun t (_ : Directions n) => mu k φ W t) := by
  intro C
  obtain ⟨hB,hU,hn,hn',ht,_,hm,_⟩ := bound_spec n k φ P U E.α E.B
  obtain ⟨hf,hs,h₁,h₂⟩ := E.derivatives hr hu
  have hp := (E.lower_order h₁).1
  have hμ := E.multiplier_time hk hkn hr hu
  have hnet := (hμ.mul hp (fun t ht _ => E.multiplier t ht)
    (fun t ht y => (E.bounded t ht y).1)).sub hf
  refine ⟨⟨?_,hf.restrict Subset.rfl hB,hnet.restrict Subset.rfl hn'⟩,
    ⟨fun j hj' t ht y => (hj j hj' t ht y).trans hB,?_,?_,?_,?_,
      (E.time_bound hk hkn hr hu).restrict Subset.rfl ht⟩,
    (hμ.restrict Subset.rfl hm).2⟩
  · intro t h y
    rw [abs_of_pos (E.speed_pos t h y)]
    exact ⟨(hu t h y).trans hU,(E.net_bound hu t h y).trans hn⟩
  · exact fun t h x y => (hs t h x y).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg dist_nonneg _))
  · exact fun t h r h' x => (h₁ t h r h' x).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (abs_nonneg _) _))
  · exact fun t h r h' x => (h₂ t h r h' x).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (abs_nonneg _) _))
  · intro t h y
    rw [(E.evolution t h y).deriv]
    exact (E.integration.order_zero t h y).2.trans hB


/-- Estimates for the actual radial graphs, with a single exponent
and constant on all intervals and at all admissible centers. -/
structure Global (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds) (W : ℝ → Slice n)
    (α C : ℝ) : Prop where
  centers : ∀ a, 0 ≤ a → ∃ z, closedBall z (4 * P.δ) ⊆ body (W a)
  ball : ∀ a, 0 ≤ a → ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
    ∀ t ∈ Ico a (a + P.duration), closedBall z (2 * P.δ) ⊆ body (W t)
  chart : ∀ a, 0 ≤ a → ∀ z, closedBall z (4 * P.δ) ⊆ body (W a) →
    ∀ h : ∀ t ∈ Ico a (a + P.duration), Regular W z t,
      (graph h).radiiBound P.δ P.D ∧ Speeds k φ (graph h) α C ∧ Derivatives (graph h) α C
  multiplier : ∀ t, 0 ≤ t → |mu k φ W t| ≤ C
  holder : ∀ t, 0 ≤ t → ∀ s, 0 ≤ s →
    dist (mu k φ W t) (mu k φ W s) ≤ C * |t-s| ^ (α/2)

/-- The time estimate on the multiplier holds for any two nonnegative
times. For nearby times we take a center at the earlier time. -/
theorem global (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ P : Continuation.Bounds, ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0, Global k φ P W α C := by
  obtain ⟨P,U,b⟩ := bounds_along hk hkn hd hw
  obtain ⟨α,hα,B,hB,h⟩ := b.estimates hk hkn hd
  let C := bound n k φ P U α B
  obtain ⟨h₁,_,_,_,_,hM,_,hD⟩ := bound_spec n k φ P U α B
  have hC : 0 < C := hB.trans_le h₁
  have hc (a : ℝ) (ha : 0 ≤ a) (z : Ambient n) (hz : closedBall z (4 * P.δ) ⊆ body (W a))
      (hI : ∀ t ∈ Ico a (a + P.duration), Regular W z t) :
      (graph hI).radiiBound P.δ P.D ∧ Speeds k φ (graph hI) α C ∧
        Derivatives (graph hI) α C ∧ Temporal (Ico a (a + P.duration)) (α/2) C
          (fun t (_ : Directions n) => mu k φ W t) := by
    obtain ⟨hj,E,he,hE⟩ := h a ha z hz hI
    have hg := b.geometry _ (add_pos_of_nonneg_of_pos ha P.duration_pos)
    have hs : SolvesOn k φ W 0 (a + P.duration) := fun t ht => hw t ht.1
    have hr := (graph hI).radii_bound hs hg (Ico_subset_Ico_left ha) (b.forward hk hkn ha hz)
    have hu : ∀ t ∈ Ico a (a + P.duration), ∀ y, (graph hI).F k t y ≤ U :=
      fun t ht y => b.data.speed t (ha.trans ht.1) _
    have hb := chart_bounds hk hkn E (by rwa [hE]) hr hu
    rw [he,hE] at hb
    exact ⟨hr,hb⟩
  refine ⟨P,α,hα,C,hC,fun _ ha => b.centers ha,fun _ ha _ hz => b.forward hk hkn ha hz,
    fun a ha z hz hI => ?_,fun t ht => (b.data.multiplier t ht).trans hM,?_⟩
  · obtain ⟨hr,hf,hρ,_⟩ := hc a ha z hz hI
    exact ⟨hr,hf,hρ⟩
  have ht₀ (t s : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) :
      dist (mu k φ W t) (mu k φ W s) ≤ C * |t-s| ^ (α/2) := by
    by_cases hnear : s < t + P.duration
    · obtain ⟨z,hz⟩ := b.centers ht
      have hb := b.forward hk hkn ht hz
      have hI r (hr : r ∈ Ico t (t + P.duration)) :=
        regular_of_ball (hw r (ht.trans hr.1)) P.radius_pos (hb r hr)
      obtain ⟨u⟩ := directions_nonempty n
      exact (hc t ht z hz hI).2.2.2 t ⟨le_rfl,lt_add_of_pos_right _ P.duration_pos⟩ s ⟨hts,hnear⟩ u
    have hdist : P.duration ≤ |t-s| := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith
    have hd' := Real.rpow_le_rpow P.duration_pos.le hdist (half_pos hα.1).le
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos P.duration_pos (α/2))).mp hD
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (b.data.multiplier t ht)
      (b.data.multiplier s (ht.trans hts))).trans (hh.trans (mul_le_mul_of_nonneg_left hd' hC.le)))
  intro t ht s hs
  rcases le_total t s with hts | hts
  · exact ht₀ t s ht hts
  rw [dist_comm,abs_sub_comm]
  exact ht₀ s t hs hts

end ChristoffelMinkowski.Spherical.FullInterval

