module

public import ChristoffelMinkowski.WeightedOperator

/-!
# The inequalities for the exponentially weighted speeds

We use the zero order bounds in (6.2) before the application
of the local maximum principle and the weak Harnack inequality.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B t s p C R r : ℝ}
    {x y : E m}
open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b d T : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}

open LowerSpeed

variable {k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n}
    {I : Set ℝ} {P : Bounds} {Q : Parameters} {G : Graph W z I} {u : Directions n}
    {A : ℝ → (Directions n → ℝ) →ₗ[ℝ] (Directions n → ℝ)}

theorem pointwise_weight (hk : 0 < k) (hkn : k ≤ n) (hl : 0 < l) (hL : 0 < L)
    (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s)
    (h : ∀ t ∈ I, Regular W z t) (ht : t ∈ I)
    (hu : ∀ u, (graph h).F k t u ≤ Q.U)
    (hK : Q.K = (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)
    (hB : Q.B = P.M * P.H) (a b : ℝ)
    {x : Ambient n} (hx : x ∈ tube n)
    (q : CoordinateChange k P (graph h) l L t (directionOf x)) :
    ∃ A b', Coefficients (min (l / 4) 1) (max (L * 4) 1)
      (n * (driftBound P Q.U L * 2)) A b' ∧
      (a = -Q.γ → operator A b' (multiple a b (speed k W z)) x t ≤ 0) ∧
      (a = Q.γ → 0 ≤ operator A b' (multiple a b (speed k W z)) x t) := by
  let F := (graph h).F k t (directionOf x)
  obtain ⟨d₁,d₂,he,hd,h₁,h₂⟩ := q.speed_equation hk hkn
  have hx' := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1 / 2).trans hx.1)
  have hr := hw.self_of_nhds.radii ((graph h).label t (directionOf x))
  have hf : 0 ≤ F := (curvatureSpeed_pos k fun i => inv_pos.mp (hr.1 i)).le
  rw [← hK] at h₁
  rw [← hB] at h₂
  have hop : |-q.J.dt + q.spatial| ≤ Q.γ * F := by
    rw [he]
    exact operator_bound hf (hu _) Q.square_nonneg Q.anisotropy_nonneg hd h₁ h₂
  refine ⟨_,_,coefficients q.J q.A (lowerCoeff q) hl hL ⟨hx.1.le,hx.2.le⟩ q.elliptic
    (lower_estimate q (hu _)),?_⟩
  rw [operator_multiple _ _ _ _ (speed_smooth hkn hw.self_of_nhds (h _ ht) hx'),
    speed_operator hkn hw (h _ ht) h hx']
  have hv : speed k W z x t = F := speed_at hkn hw.self_of_nhds (h _ ht) hx'
  rw [hv]
  unfold CoordinateChange.spatial at hop
  unfold lowerCoeff
  constructor
  · intro ha
    rw [ha]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    linarith only [(abs_le.mp hop).1]
  · intro ha
    rw [ha]
    apply mul_nonneg (Real.exp_pos _).le
    linarith only [(abs_le.mp hop).2]

theorem both_weights (hk : 0 < k) (hkn : k ≤ n) (hl : 0 < l) (hL : 0 < L)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (h : ∀ t ∈ I, Regular W z t)
    (hu : ∀ t ∈ I, ∀ u, (graph h).F k t u ≤ Q.U)
    (hK : Q.K = (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)
    (hB : Q.B = P.M * P.H) (a b : ℝ) {J : Set ℝ}
    (hi : J ⊆ I ∩ Ioi 0)
    (hc : ∀ t ∈ J, ∀ u, Nonempty (CoordinateChange k P (graph h) l L t u)) :
    Subsolution (tube n ×ˢ J) (min (l / 4) 1) (max (L * 4) 1)
      (n * (driftBound P Q.U L * 2)) (multiple (-Q.γ) a (speed k W z)) ∧
    Super (tube n ×ˢ J) (min (l / 4) 1) (max (L * 4) 1)
      (n * (driftBound P Q.U L * 2)) 0 (multiple Q.γ b (speed k W z)) := by
  have he (t : ℝ) (ht : t ∈ J) : ∀ᶠ u in 𝓝 t, SolvesAt k φ W u :=
    (eventually_gt_nhds (hi ht).2).mono fun u hu => hw u hu.le
  have hh (t) (ht : t ∈ J) (c d : ℝ) :
      Angular t t (multiple c d (speed k W z)) (weighted c d ((graph h).F k)) := by
    have hu' (s) (hs : s ∈ Icc t t) : SolvesAt k φ W s :=
      hw s ((hi ht).2.le.trans hs.1)
    have h' (s) (hs : s ∈ Icc t t) : Regular W z s :=
      h s (by rw [Icc_self,mem_singleton_iff] at hs; exact hs.symm ▸ (hi ht).1)
    exact angular_multiple c d hkn hu' h' Subset.rfl
  have hx {x : Ambient n} (h : x ∈ tube n) : x ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1 / 2).trans h.1)
  have hn (t) (ht : t ∈ J) (c d : ℝ) (x : Ambient n) (h : x ∈ tube n) :
      0 ≤ multiple c d (speed k W z) x t := by
    rw [(hh t ht c d).value _ (left_mem_Icc.mpr le_rfl) _ (hx h)]
    exact (hh t ht c d).nonneg _ (left_mem_Icc.mpr le_rfl) _
  constructor
  · refine ⟨fun p hp => (hh _ hp.2 _ _).smooth _ (left_mem_Icc.mpr le_rfl) _ (hx hp.1),
      fun p hp => hn _ hp.2 _ _ _ hp.1,fun p hp => ?_⟩
    obtain ⟨A,b',hA,h₁,_⟩ := pointwise_weight hk hkn hl hL (he _ hp.2) h (hi hp.2).1
      (hu _ (hi hp.2).1) hK hB (-Q.γ) a hp.1 (Classical.choice (hc _ hp.2 _))
    exact ⟨A,b',hA,h₁ rfl⟩
  · refine ⟨fun p hp => (hh _ hp.2 _ _).smooth _ (left_mem_Icc.mpr le_rfl) _ (hx hp.1),
      fun p hp => hn _ hp.2 _ _ _ hp.1,fun p hp => ?_⟩
    obtain ⟨A,b',hA,_,h₂⟩ := pointwise_weight hk hkn hl hL (he _ hp.2) h (hi hp.2).1
      (hu _ (hi hp.2).1) hK hB Q.γ b hp.1 (Classical.choice (hc _ hp.2 _))
    exact ⟨A,b',hA,by rw [neg_zero]; exact h₂ rfl⟩

end ChristoffelMinkowski.Parabolic
