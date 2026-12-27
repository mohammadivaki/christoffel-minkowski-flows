module

public import ChristoffelMinkowski.FiniteIntervalBall
import Mathlib.Tactic.Linarith

/-!
# Lemmas 6.1 and 6.2 before the upper endpoint

For $a\geq\varepsilon$ we use the speed equation from
$a-\varepsilon$ onwards. For $a<\varepsilon$ we use the short
solution through $a+\varepsilon$ and the interior estimate thereafter.
All constants are independent of the endpoint. We apply the spatial
estimate and the difference quotient argument on compact subintervals
with these same constants.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

namespace FiniteGeometry

variable (b : FiniteGeometry k φ P W U)

include b

/-- The Hölder estimate holds on the full half-open interval of
Lemma 5.1, including its initial time. -/
theorem full_speed (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {T : ℝ}, SolvesOn k φ W 0 T → ∀ a ∈ Ico 0 T, ∀ z,
        closedBall z (4 * P.δ) ⊆ body (W a) →
        ∀ {I : Set ℝ} (h : ∀ t ∈ I, Regular W z t),
          Parabolic (times P a T) β K ((graph h).F k) := by
  obtain ⟨ε,hε,hw₀,hback⟩ := b.backward hd
  obtain ⟨β,hβ,h⟩ := speed_interior hk hkn hd b.size b.anisotropy b.positive.le
  obtain ⟨B,hB,hb⟩ := compact_speed_holder hkn isCompact_Icc hw₀ P.radius_pos hβ
  obtain ⟨C,hC,hc⟩ := h ε hε
  refine ⟨β,hβ,B+C,add_nonneg hB hC,?_⟩
  intro T hw a ha z hz I hI
  let S := min (a + P.duration) T
  have hs : SolvesOn k φ W 0 S := hw.restrict le_rfl (min_le_right _ _)
  have hu (t) (ht : t ∈ Ico 0 S) := b.data.speed t (domain_of_solves hs ht)
  have hf := b.forward hk hkn hw ha hz
  rcases le_total ε a with he|he
  · have hi : ∀ t ∈ Ioo (a-ε) S, closedBall z (2 * P.δ) ⊆ body (W t) := by
      intro t ht
      rcases lt_or_ge t a with h'|h'
      · exact hback hw ha hz he t ⟨ht.1,h'⟩
      exact hf t ⟨h',ht.2⟩
    have hp := sub_nonneg.mpr he
    have hpar := hc rfl hs hp hi (fun t ht => hu t ⟨hp.trans ht.1.le,ht.2⟩) hI
    rw [sub_add_cancel] at hpar
    exact hpar.restrict Subset.rfl (le_add_of_nonneg_left hB)
  have he' : a+ε ≤ 2*ε := by linarith
  by_cases hlt : a+ε < S
  · have hi : Icc a (a+ε) ⊆ Icc 0 (2*ε) :=
      fun _ h => ⟨ha.1.trans h.1,h.2.trans he'⟩
    have hj : Icc a (a+ε) ⊆ times P a T := fun _ h => ⟨h.1,h.2.trans_lt hlt⟩
    exact Parabolic.join (le_add_of_nonneg_right hε.le) hlt hβ.1 hB hC
      (hb hi (fun t ht => hf t (hj ht)) hI)
      (hc rfl hs ha.1 (fun t ht => hf t (Ioo_subset_Ico_self ht))
        (fun t ht => hu t ⟨ha.1.trans ht.1.le,ht.2⟩) hI)
  have hi : times P a T ⊆ Icc 0 (2*ε) :=
    fun _ h => ⟨ha.1.trans h.1,h.2.le.trans ((le_of_not_gt hlt).trans he')⟩
  exact (hb hi hf hI).restrict Subset.rfl (le_add_of_nonneg_right hC)

/-- Only smoothness on the compact subinterval is used for derivatives
of order greater than two. Their bounds do not enter the constants. -/
theorem estimates (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ B > 0,
    ∀ {T : ℝ}, SolvesOn k φ W 0 T → ∀ a ∈ Ico 0 T, ∀ z,
      closedBall z (4 * P.δ) ⊆ body (W a) →
      ∀ r ∈ times P a T, ∀ h : ∀ t ∈ Icc a r, Regular W z t,
      UniformJets (graph h) (Icc a r) 2 B ∧
        ∃ E : Estimates k φ P U (graph h), E.α = α ∧ E.B = B := by
  obtain ⟨C,hC⟩ := b.data.estimates hk hkn hd
  obtain ⟨β,hβ,K,hK,hf⟩ := b.full_speed hk hkn hd
  obtain ⟨α,hα,hαβ,S,hS,hs⟩ := BellmanChart.spatial_estimate hk hkn P hβ C hK
  obtain ⟨B,hB,hB',he⟩ := BellmanChart.estimates_of_spatial hk hkn hd P C U hα hαβ hK hS
  refine ⟨α,hα,B,hB',?_⟩
  intro T hw a ha z hz r hr h
  have hi : Icc a r ⊆ times P a T := fun _ h => ⟨h.1,h.2.trans_lt hr.2⟩
  have hj := hi.trans (times_subset ha)
  have hij := hj.trans (domain_of_solves hw)
  have hc t (ht : t ∈ Icc a r) := b.forward hk hkn hw ha hz t (hi ht)
  obtain ⟨hjets,_,hgeom⟩ := hC _ hij (convex_Icc _ _) z hc h
  have hspeed := (hf hw a ha z hz h).restrict hi le_rfl
  have hsp := hs b.data hij hc h hjets hspeed.1
  have hb := BellmanChart.compact_bootstrap isCompact_Icc
    (fun t ht => hw t (hj ht)) Subset.rfl hc h α B
  obtain ⟨E,hα',hE⟩ := he b.data hij (nonempty_Icc.mpr hr.1) (convex_Icc _ _)
    hc h hjets hspeed hsp hb
  obtain ⟨E',h₁,h₂⟩ := hgeom E (hB.trans_eq hE.symm)
  exact ⟨fun j hj t ht y => (hjets j hj t ht y).trans hB,E',h₁.trans hα',h₂.trans hE⟩

end FiniteGeometry
end ChristoffelMinkowski.Spherical.FullInterval
