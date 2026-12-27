module

public import ChristoffelMinkowski.GraphHolder

/-!
# The estimate for F in Lemma 6.1

The upper speed bound is the one proved in Lemma 5.2. The time
discarded before applying the interior estimate is fixed on the
windows of Lemma 6.5. We estimate the net speed after controlling
the multiplier as in Lemma 6.2.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {Z : Slice n} {P : Bounds}
    {a T U : ℝ} {z : Ambient n} {I : Set ℝ}

theorem zeroBound_nonneg (P : Bounds) (n k : ℕ) (U : ℝ) : 0 ≤ zeroBound P n k U :=
  mul_nonneg (add_nonneg zero_le_one (mul_nonneg P.multiplier_nonneg P.hess_nonneg))
    (mul_nonneg (inv_nonneg.mpr (mul_nonneg P.eps_pos.le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (sq_nonneg _))

theorem speed_interior (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H) (hU : 0 ≤ U) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {W : ℝ → Slice n} {a T : ℝ} {z : Ambient n} {I : Set ℝ},
      W 0 = Z → SolvesOn k φ W 0 T → 0 ≤ a →
      (∀ t ∈ Ioo a T, closedBall z (2 * P.δ) ⊆ body (W t)) →
      (∀ t ∈ Ioo a T, ∀ y, speedF k W t y ≤ U) →
      ∀ hI : ∀ s ∈ I, Regular W z s, Parabolic (Ico (a+ε) T) α K ((graph hI).F k) := by
  obtain ⟨l,L,hl,hL,hq⟩ := uniform_coordinates hk hkn hd hb ha U
  obtain ⟨α,hα,h⟩ := ChristoffelMinkowski.Parabolic.speed_estimate n hl hL
    (driftBound P U L) (zeroBound_nonneg P n k U) hU
  refine ⟨α,hα,fun ε hε => ?_⟩
  obtain ⟨K,hK,hs⟩ := h ε hε
  refine ⟨K,hK,?_⟩
  intro W a T z I h₀ hw ha' hz hu hI
  have hi : Ioo a T ⊆ Ico 0 T := fun _ h => ⟨ha'.trans h.1.le,h.2⟩
  have hr t (h : t ∈ Ioo a T) :=
    regular_of_ball (hw t (hi h)) P.radius_pos (hz t h)
  have hc := hq h₀ (fun t h => ⟨T,hw,hi h⟩) hz hu hr
  have he := round_linear (G := graph hr) (P := P) (l := l) (L := L) (U := U) hk hkn
    (fun t ht u => hu t ht (label W z t u)) (fun t ht => hc t ⟨ht,ha'.trans_lt ht.1⟩)
  exact hs hkn (fun t ht => hw t (hi ht)) hr hu hI he


/-- We include the first half of a finite interval using compactness.
No smooth extension of the flow at the upper endpoint is used. -/
theorem finite_speed_holder (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H)
    (h₀ : W 0 = Z) (hw : SolvesOn k φ W 0 T) (ha' : a ∈ Ioo 0 T)
    (hu : ∀ t ∈ Ico 0 T, ∀ y, speedF k W t y ≤ U) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ z, (∀ t ∈ Ico a T,
      closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ s ∈ Ico a T, Regular W z s, Parabolic (Ico a T) α K ((graph h).F k) := by
  have ht := Ioo_subset_Ico_self ha'
  obtain ⟨y⟩ := directions_nonempty n
  have hU : 0 ≤ U := (curvatureSpeed_pos k
    (fun i => inv_pos.mp (((hw a ht).radii y).1 i))).le.trans (hu a ht y)
  obtain ⟨α,hα,h⟩ := speed_interior hk hkn hd hb ha hU
  let ε := (T-a)/2
  have he : 0 < ε := half_pos (sub_pos.mpr ha'.2)
  have h₁ : a ≤ a+ε := le_add_of_nonneg_right he.le
  have h₂ : a+ε < T := by unfold ε; linarith [ha'.2]
  have hi : Icc a (a+ε) ⊆ Ico a T := fun _ h => ⟨h.1,h.2.trans_lt h₂⟩
  have hj : Ico a T ⊆ Ico 0 T := Ico_subset_Ico_left ha'.1.le
  obtain ⟨B,hB,hb'⟩ := compact_speed_holder hkn isCompact_Icc
    (fun t h => hw t (hj (hi h))) P.radius_pos hα
  obtain ⟨C,hC,hc⟩ := h ε he
  refine ⟨α,hα,B+C,add_nonneg hB hC,fun z hz hI => ?_⟩
  exact Parabolic.join h₁ h₂ hα.1 hB hC
    (hb' Subset.rfl (fun t ht => hz t (hi ht)) hI)
    (hc h₀ hw ha'.1.le (fun t ht => hz t (Ioo_subset_Ico_self ht))
      (fun t ht => hu t (hj (Ioo_subset_Ico_self ht))) hI)

/-- A single exponent and constant on all windows. -/
theorem uniform_speed_holder (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H)
    (h₀ : W 0 = Z) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hU : 0 < U)
    (hu : ∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ U) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → ∀ z, (∀ t ∈ Ico a (a + P.duration),
      closedBall z (2 * P.δ) ⊆ body (W t)) →
      ∀ h : ∀ s ∈ window P a, Regular W z s,
      Parabolic (window P a) α K ((graph h).F k) := by
  obtain ⟨α,hα,h⟩ := speed_interior hk hkn hd hb ha hU.le
  obtain ⟨B,hB,hb'⟩ := compact_speed_holder hkn (isCompact_Icc (a := 0) (b := P.duration))
    (fun t h => hw t h.1) P.radius_pos hα
  obtain ⟨C,hC,hc⟩ := h (P.duration / 4) (div_pos P.duration_pos (by norm_num))
  refine ⟨α,hα,max B C,hB.trans (le_max_left _ _),fun a ha' z hz hI => ?_⟩
  by_cases hx : a = 0
  · subst a
    have hi : window P 0 ⊆ Ico 0 (0 + P.duration) := by simp [window,start]
    have hj : window P 0 ⊆ Icc 0 P.duration := by
      simpa only [zero_add] using hi.trans Ico_subset_Icc_self
    exact (hb' hj (fun t ht => hz t (hi ht)) hI).restrict Subset.rfl (le_max_left _ _)
  · have hs : SolvesOn k φ W 0 (a + P.duration) := fun t ht => hw t ht.1
    have hf := hc h₀ hs ha' (fun t ht => hz t (Ioo_subset_Ico_self ht))
      (fun t ht => hu t (ha'.trans ht.1.le)) hI
    exact hf.restrict (by simp [window,start,hx]) (le_max_right _ _)

end ChristoffelMinkowski.Continuation.Radial
