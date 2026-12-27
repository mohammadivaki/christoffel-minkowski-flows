module

public import ChristoffelMinkowski.LocalMaximumWindows
public import ChristoffelMinkowski.FullIntervalGeometry
public import ChristoffelMinkowski.LiebermanProof

/-!
# Equation (6.5) along the flow

The bounds of Sections 3 through 5 fix the duration of a radial
chart, the coefficient bounds and the exponential weight. For every
positive exponent and each pair of nested intervals the constant
in (6.5) is uniform in the starting time and the admissible center.
The integral uses the round measure in the radial coordinates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation Continuation.Radial LowerSpeed ChristoffelMinkowski.Parabolic

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ}
    {s ℓ α : ℝ} {z : Ambient n} {I : Set ℝ}

/-- The peak of F is unchanged when we pass from the original labels
to the radial coordinates of the chart. -/
theorem peak_in_radial_chart (G : Graph W z I) (k : ℕ) {J : Set ℝ} (hj : J ⊆ I) :
    peak J (speedF k W) = peak J (G.F k) := by
  unfold peak
  congr 1
  ext v
  constructor
  · rintro ⟨⟨t,u⟩,ht,rfl⟩
    obtain ⟨y,rfl⟩ := G.onto t (hj ht.1) u
    exact ⟨(t,y),⟨ht.1,mem_univ _⟩,rfl⟩
  · rintro ⟨⟨t,u⟩,ht,rfl⟩
    exact ⟨(t,G.label t u),⟨ht.1,mem_univ _⟩,rfl⟩

/-- Equation (6.5) in Lemma 6.4, including every p > 0 and
0 < α < β ≤ 1. The duration ℓ can equal the full duration in Lemma 5.1. -/
theorem equation_6_5 (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ P : Continuation.Bounds, ∃ γ > 0,
      (∀ s, 0 ≤ s → ∃ z, closedBall z (4 * P.δ) ⊆ body (W s)) ∧
      ∀ ℓ ∈ Ioc (0:ℝ) P.duration, ∀ p > (0:ℝ), ∀ α β : ℝ, 0 < α → α < β → β ≤ 1 →
        ∃ C > 0, ∀ s, 0 ≤ s → ∀ z, closedBall z (4 * P.δ) ⊆ body (W s) →
          ∃ h : ∀ t ∈ Ico s (s+ℓ), Regular W z t,
            let F := (graph h).F k
            peak (lateInterval s ℓ α) (speedF k W) = peak (lateInterval s ℓ α) F ∧
            peak (lateInterval s ℓ α) F ≤
              Real.exp (γ*ℓ) * peak (lateInterval s ℓ α) (weighted (-γ) s F) ∧
            Real.exp (γ*ℓ) * peak (lateInterval s ℓ α) (weighted (-γ) s F) ≤
              C * lp (area n) p (lateInterval s ℓ β) F := by
  obtain ⟨P,U,b⟩ := FullInterval.bounds_along hk hkn hd hw
  obtain ⟨l,L,hl,hL,hc⟩ := uniform_coordinates hk hkn hd b.size b.anisotropy U
  have hc' : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hK : 0 < (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ :=
    inv_pos.mpr (mul_pos P.eps_pos (Real.rpow_pos_of_pos hc' _))
  have hl' : 0 < min (l/4) 1 := by positivity
  have hL' : min (l/4) 1 ≤ max (L*4) 1 := (min_le_right _ _).trans (le_max_right _ _)
  obtain ⟨Q,hq,_,hK',hB,_⟩ := sphere_estimates (hk.trans_le hkn) hl' hL'
    (n * (driftBound P U L * 2)) P.duration_pos b.positive hK.le
    (mul_nonneg P.multiplier_nonneg P.hess_nonneg)
  have hγ : 0 < Q.γ := mul_pos
    (mul_pos (hK'.symm ▸ hK) Q.speed_pos)
    (add_pos_of_pos_of_nonneg Q.speed_pos Q.anisotropy_nonneg)
  obtain ⟨q,D,R,H⟩ := harnack (Nat.succ_pos n) hl' hL' (n * (driftBound P Q.U L * 2))
  refine ⟨P,Q.γ,hγ,fun _ hs => b.centers hs,?_⟩
  intro ℓ hℓ p hp α β hα hαβ hβ
  obtain ⟨C,hC,hmax⟩ := H.windows (hl'.trans_le hL') hp hℓ.1 hα hαβ hβ hγ.le
  refine ⟨C,hC,?_⟩
  intro s hs z hz
  let I := Ico s (s+ℓ)
  have hi : I ⊆ Ico s (s+P.duration) := Ico_subset_Ico_right (add_le_add_right hℓ.2 s)
  have hb (t) (ht : t ∈ I) := b.forward hk hkn hs hz t (hi ht)
  have hw' (t) (ht : t ∈ I) := hw t (hs.trans ht.1)
  have h (t) (ht : t ∈ I) := regular_of_ball (hw' t ht) P.radius_pos (hb t ht)
  have hu (t) (ht : t ∈ I) := b.data.speed t (hs.trans ht.1)
  have hu' (t) (ht : t ∈ I) (u) : (graph h).F k t u ≤ Q.U :=
    (hu t ht _).trans_eq hq.symm
  have hi' (t) (ht : t ∈ I) : ∃ T, SolvesOn k φ W 0 T ∧ t ∈ Ico 0 T :=
    ⟨t+1, fun _ hr => hw _ hr.1, hs.trans ht.1,lt_add_one _⟩
  have hj : Ioo s (s+ℓ) ⊆ I ∩ Ioi 0 :=
    fun _ ht => ⟨Ioo_subset_Ico_self ht,hs.trans_lt ht.1⟩
  have hsub := (both_weights hk hkn hl hL hw h hu' hK' hB s s hj
    (fun t ht => hc rfl hi' hb hu h t (hj ht))).1
  refine ⟨h,peak_in_radial_chart (graph h) k (lateInterval.subset hℓ.1 (hαβ.le.trans hβ)),?_⟩
  refine hmax (V := (graph h).F k) (U := Q.U) ?_ hsub (speed_cont hkn hw' h) ?_
  · intro t ht
    exact angular_multiple (-Q.γ) s hkn hw' h
      (by rw [Icc_self]; exact singleton_subset_iff.mpr ht)
  · intro t ht u
    have hr := (hw' t ht).radii ((graph h).label t u)
    exact ⟨(curvatureSpeed_pos k fun i => inv_pos.mp (hr.1 i)).le,hu' t ht u⟩

end ChristoffelMinkowski.Spherical
