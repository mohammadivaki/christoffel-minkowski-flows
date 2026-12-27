module

public import ChristoffelMinkowski.WeightInequalities

/-!
# Lemma 6.4 on the radial graphs of the solution

Both weighted estimates hold with the same exponent and with
the same measure on the overlap in (6.5).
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

theorem speed_cont (hkn : k ≤ n) (hw : ∀ t ∈ I, SolvesAt k φ W t) (h : ∀ t ∈ I, Regular W z t) :
    ContinuousOn (fun q : ℝ × Directions n => (graph h).F k q.1 q.2) (I ×ˢ univ) := by
  let f (q : ℝ × Directions n) := (q.2.val,q.1)
  have hc : Continuous f := (continuous_subtypeVal.comp continuous_snd).prodMk continuous_fst
  refine ContinuousOn.congr (f := (speed k W z).uncurry ∘ f)
    (fun q hq => ?_) (fun q hq => ?_)
  · have hn : q.2.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    exact ((speed_smooth hkn (hw q.1 hq.1) (h _ hq.1) hn).continuousAt.comp
      (f := f) hc.continuousAt).continuousWithinAt
  · exact (Speed.value hkn (hw q.1 hq.1) (h _ hq.1) q.2).symm

theorem graph_estimates (hk : 0 < k) (hkn : k ≤ n) (hl : 0 < l) (hL : 0 < L)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hs : 0 ≤ s)
    (hi : Ico s (s+2*Q.ℓ) = I)
    (h : ∀ t ∈ I, Regular W z t)
    (hu : ∀ t ∈ I, ∀ u, (graph h).F k t u ≤ Q.U)
    (hK : Q.K = (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)
    (hB : Q.B = P.M * P.H)
    (hc : ∀ t ∈ I ∩ Ioi 0, ∀ u, Nonempty (CoordinateChange k P (graph h) l L t u))
    (H : SphereEstimates n (min (l / 4) 1) (max (L * 4) 1) (n * (driftBound P Q.U L * 2)) Q) :
    Nonempty (Lieberman k P Q (graph h) s) := by
  subst I
  let J := Ioo s (s+2*Q.ℓ)
  have hj : J ⊆ Ico s (s+2*Q.ℓ) ∩ Ioi 0 :=
    fun _ ht => ⟨Ioo_subset_Ico_self ht,hs.trans_lt ht.1⟩
  have hw' (t) (ht : t ∈ Ico s (s+2*Q.ℓ)) := hw t (hs.trans ht.1)
  obtain ⟨A,hA⟩ := spatial_operator hc
  obtain ⟨hsub,hsuper⟩ := both_weights hk hkn hl hL hw h hu hK hB s (s+Q.shift) hj
    (fun t ht => hc t (hj ht))
  have h₁ := Q.shift_pos
  have h₂ := Q.shift_lt
  have h₃ := Q.length_pos
  have h₄ : Icc (s+Q.shift) (s+Q.shift+Q.ℓ) ⊆ J :=
    fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩

  have h₅ : Icc (s+Q.shift) (s+Q.ℓ) ⊆ J :=
    fun _ ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  refine ⟨l,L,hl,A,speed_cont hkn hw' h,fun t ht => hA t (hj ht),?_,?_⟩
  · intro _ _
    exact H.maximum (angular_multiple (-Q.γ) s hkn hw' h (h₅.trans Ioo_subset_Ico_self))
      (hsub.mono (prod_mono Subset.rfl (Ioo_subset_Icc_self.trans h₅)))
  · intro _ _ _
    exact H.harnack (angular_multiple Q.γ (s+Q.shift) hkn hw' h (h₄.trans Ioo_subset_Ico_self))
      (hsuper.mono (prod_mono Subset.rfl h₄))

theorem local_estimates {Z : Slice n} (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H)
    (h₀ : W 0 = Z) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    LocalEstimates k P W := by
  intro U hU hu
  obtain ⟨l,L,hl,hL,hc⟩ := uniform_coordinates hk hkn hd hb ha U
  have hc' : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hK : 0 ≤ (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ :=
    (inv_pos.mpr (mul_pos P.eps_pos (Real.rpow_pos_of_pos hc' _))).le
  obtain ⟨Q,hq,hℓ,hK',hB,H⟩ := sphere_estimates (hk.trans_le hkn)
    (show 0 < min (l/4) 1 by positivity)
    ((min_le_right _ _).trans (le_max_right (L*4) _)) (n * (driftBound P U L * 2))
    P.duration_pos hU hK (mul_nonneg P.multiplier_nonneg P.hess_nonneg)
  refine ⟨Q,hq,hℓ,hK',hB,?_⟩
  intro s hs z hz
  let I := Ico s (s+2*Q.ℓ)
  have h (t) (ht : t ∈ I) :=
    regular_of_ball (hw t (hs.trans ht.1)) P.radius_pos (hz t ht)
  have hi (t) (ht : t ∈ I) : ∃ T, SolvesOn k φ W 0 T ∧ t ∈ Ico 0 T :=
    ⟨t+1, fun _ hr => hw _ hr.1, hs.trans ht.1,lt_add_one _⟩
  have hu' (t) (ht : t ∈ I) := hu t (hs.trans ht.1)
  exact ⟨graph h,graph_estimates hk hkn hl hL hw hs rfl h
    (fun t ht y => (hu' t ht _).trans_eq hq.symm) hK' hB (hc h₀ hi hz hu' h) (by rwa [hq])⟩

end ChristoffelMinkowski.Parabolic
