module

public import ChristoffelMinkowski.FiniteIntervalSpeed
import Mathlib.Tactic.Linarith

/-!
# Estimates up to an excluded endpoint

Every pair of times belongs to a compact initial subinterval ending
at the later of the two times. The constants for these subintervals
are uniform. Thus all the Hölder estimates hold on the entire
half-open interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

private theorem on_prefixes (h : ∀ t ∈ times P a T, Regular W z t)
    (hc : ∀ r ∈ times P a T, ∀ h' : ∀ t ∈ Icc a r, Regular W z t,
      Speeds k φ (graph h') α C ∧ Derivatives (graph h') α C ∧
        Temporal (Icc a r) (α/2) C (fun t (_ : Directions n) => mu k φ W t)) :
    Speeds k φ (graph h) α C ∧ Derivatives (graph h) α C ∧
      Temporal (times P a T) (α/2) C (fun t (_ : Directions n) => mu k φ W t) := by
  have one (t) (ht : t ∈ times P a T) :=
    hc t ht (fun r hr => h r ⟨hr.1,hr.2.trans_lt ht.2⟩)
  have both (t) (ht : t ∈ times P a T) (s) (hs : s ∈ times P a T) :=
    one (max t s) ⟨ht.1.trans (le_max_left _ _),max_lt ht.2 hs.2⟩
  refine ⟨⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_,?_,?_,?_,⟨?_,?_⟩⟩,?_⟩
  · exact fun t ht => (one t ht).1.bounded t ⟨ht.1,le_rfl⟩
  · exact fun t ht => (one t ht).1.curvature.1 t ⟨ht.1,le_rfl⟩
  · exact fun t ht s hs => (both t ht s hs).1.curvature.2
      t ⟨ht.1,le_max_left _ _⟩ s ⟨hs.1,le_max_right _ _⟩
  · exact fun t ht => (one t ht).1.normal.1 t ⟨ht.1,le_rfl⟩
  · exact fun t ht s hs => (both t ht s hs).1.normal.2
      t ⟨ht.1,le_max_left _ _⟩ s ⟨hs.1,le_max_right _ _⟩
  · exact fun j hj t ht => (one t ht).2.1.jets j hj t ⟨ht.1,le_rfl⟩
  · exact fun t ht => (one t ht).2.1.spatial t ⟨ht.1,le_rfl⟩
  · exact fun t ht s hs => (both t ht s hs).2.1.gradient
      t ⟨ht.1,le_max_left _ _⟩ s ⟨hs.1,le_max_right _ _⟩
  · exact fun t ht s hs => (both t ht s hs).2.1.hessian
      t ⟨ht.1,le_max_left _ _⟩ s ⟨hs.1,le_max_right _ _⟩
  · exact fun t ht => (one t ht).2.1.bounded t ⟨ht.1,le_rfl⟩
  · exact fun t ht => (one t ht).2.1.rate.1 t ⟨ht.1,le_rfl⟩
  · exact fun t ht s hs => (both t ht s hs).2.1.rate.2
      t ⟨ht.1,le_max_left _ _⟩ s ⟨hs.1,le_max_right _ _⟩
  · exact fun t ht s hs => (both t ht s hs).2.2
      t ⟨ht.1,le_max_left _ _⟩ s ⟨hs.1,le_max_right _ _⟩

namespace FiniteGeometry

variable (b : FiniteGeometry k φ P W U)

include b

/-- All the charts on every finite interval, with the same constants. -/
theorem charts (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ B > 0,
    ∀ {T : ℝ}, SolvesOn k φ W 0 T → ∀ a ∈ Ico 0 T, ∀ z,
      closedBall z (4 * P.δ) ⊆ body (W a) →
      ∀ h : ∀ t ∈ times P a T, Regular W z t,
      let C := bound n k φ P U α B
      (graph h).radiiBound P.δ P.D ∧ Speeds k φ (graph h) α C ∧ Derivatives (graph h) α C ∧
        Temporal (times P a T) (α/2) C (fun t (_ : Directions n) => mu k φ W t) := by
  obtain ⟨α,hα,B,hB,h⟩ := b.estimates hk hkn hd
  refine ⟨α,hα,B,hB,?_⟩
  intro T hw a ha z hz hI C
  have hg := b.geometry _ (ha.1.trans_lt ha.2) hw
  have hf := b.forward hk hkn hw ha hz
  have hr := (graph hI).radii_bound hw hg (times_subset ha) hf
  refine ⟨hr,on_prefixes hI ?_⟩
  intro r ht h'
  obtain ⟨hj,E,he,hE⟩ := h hw a ha z hz r ht h'
  have hi : Icc a r ⊆ times P a T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hr' : (graph h').radiiBound P.δ P.D := fun t h => hr t (hi h)
  have hu : ∀ t ∈ Icc a r, ∀ y, (graph h').F k t y ≤ U :=
    fun t h _ => b.data.speed t (domain_of_solves hw (times_subset ha (hi h))) _
  have hb := chart_bounds hk hkn E (by rwa [hE]) hr' hu
  rw [he,hE] at hb
  exact hb

/-- For a short time separation choose the center at the earlier time.
For larger separations the uniform bound on the multiplier suffices. -/
theorem intervals (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ C > 0,
    ∀ {T : ℝ}, SolvesOn k φ W 0 T → FiniteInterval k φ P W T α C := by
  obtain ⟨α,hα,B,hB,h⟩ := b.charts hk hkn hd
  let C := bound n k φ P U α B
  obtain ⟨h₁,_,_,_,_,hM,_,hD⟩ := bound_spec n k φ P U α B
  have hC : 0 < C := hB.trans_le h₁
  refine ⟨α,hα,C,hC,?_⟩
  intro T hw
  have hi := domain_of_solves hw
  have hμ (t) (ht : t ∈ Ico 0 T) := b.data.multiplier t (hi ht)
  have hc (a) (ha : a ∈ Ico 0 T) (z) (hz : closedBall z (4 * P.δ) ⊆ body (W a)) :=
    h hw a ha z hz (fun t ht =>
      regular_of_ball (hw t (times_subset ha ht)) P.radius_pos (b.forward hk hkn hw ha hz t ht))
  refine ⟨fun _ ha => b.centers hw ha,fun _ ha _ hz => b.forward hk hkn hw ha hz,
    fun a ha z hz => ?_,fun t ht => (hμ t ht).trans hM,?_⟩
  · obtain ⟨hr,hf,hρ,_⟩ := hc a ha z hz
    exact ⟨_,hr,radiallyConstant _,evolves _ (fun t ht => hw t (times_subset ha ht)),hf,hρ⟩
  have hpair (t s : ℝ) (ht : t ∈ Ico 0 T) (hs : s ∈ Ico 0 T) (hts : t ≤ s) :
      dist (mu k φ W t) (mu k φ W s) ≤ C * |t-s| ^ (α/2) := by
    by_cases hnear : s < t + P.duration
    · obtain ⟨z,hz⟩ := b.centers hw ht
      obtain ⟨u⟩ := directions_nonempty n
      exact (hc t ht z hz).2.2.2 t (times_left ht) s ⟨hts,lt_min hnear hs.2⟩ u
    have hdist : P.duration ≤ |t-s| := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hts)]
      linarith
    have hd' := Real.rpow_le_rpow P.duration_pos.le hdist (half_pos hα.1).le
    have hh := (div_le_iff₀ (Real.rpow_pos_of_pos P.duration_pos (α/2))).mp hD
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans ((add_le_add (hμ t ht) (hμ s hs)).trans
      (hh.trans (mul_le_mul_of_nonneg_left hd' hC.le)))
  intro t ht s hs
  rcases le_total t s with hts|hts
  · exact hpair t s ht hs hts
  rw [dist_comm,abs_sub_comm]
  exact hpair s t hs ht hts

end FiniteGeometry
end ChristoffelMinkowski.Spherical.FullInterval
