module

public import ChristoffelMinkowski.LocalMaximumSphere
public import ChristoffelMinkowski.SphericalHarnack
public import ChristoffelMinkowski.LiebermanWindows

/-!
# Common time intervals in Lemma 6.4

The earlier averaging interval has length d. The waiting time
accounts for the whole Harnack chain. By increasing the number
of subdivisions of each chord we can make the duration of a
chart as small as required.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ}
    {x y : E m}
open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b d T : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}

open LowerSpeed

theorem small_span (hm : 0 < m) (hL : 0 < L) (hR : 0 < R) (hT : 0 < T) :
    ∃ (N : ℕ) (r : ℝ), 0 < N ∧ 0 < r ∧ 16 / (N:ℝ) ≤ r ∧ r ≤ 1 ∧ r ≤ R ∧
      10 * √(m:ℝ) * r ≤ 1/8 ∧ length m L r ≤ 1 ∧ 2 * span N (length m L r) ≤ T := by
  let c := parabolicTimeScale m L
  have hc : 0 < c := parabolicTimeScale_pos hm hL
  let a := min 1 T
  have ha : 0 < a := lt_min zero_lt_one hT
  obtain ⟨N,hN⟩ := exists_nat_gt (max (max (16:ℝ) (16/R)) (max (1280 * √(m:ℝ)) (8192*c/a)))
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := (max_lt_iff.trans (and_congr max_lt_iff max_lt_iff)).mp hN
  have hn : (0:ℝ) < N := by linarith
  let r := 16 / (N:ℝ)
  have hr : 0 < r := by unfold r; positivity
  have h₅ : 2 * span N (length m L r) ≤ a := by
    change 2 * ((8 * (N:ℝ) + 8) * (c * (16 / (N:ℝ)) ^ 2)) ≤ a
    have hu : 8192 * c ≤ a * (N:ℝ) := by linarith [(div_lt_iff₀ ha).mp h₄]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hu hn.le,
      mul_nonneg (show 0 ≤ (N:ℝ)-1 by linarith) hc.le]
  refine ⟨N,r,by exact_mod_cast hn,hr,le_rfl,(div_le_one hn).mpr h₁.le,
    (div_le_iff₀ hn).mpr (by linarith [(div_lt_iff₀ hR).mp h₂]),?_,?_,h₅.trans (min_le_right _ _)⟩
  · unfold r
    rw [← mul_div_assoc,div_le_iff₀ hn]
    linarith
  · linarith [span_lower N (length_pos hm hL hr),show a ≤ 1 from min_le_left _ _]

structure SphereEstimates (n : ℕ) (l L B : ℝ) (Q : Parameters) : Prop where
  maximum : ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s : ℝ},
    Angular (s+Q.shift) (s+Q.ℓ) w V →
    Subsolution (tube n ×ˢ Ioo (s+Q.shift) (s+Q.ℓ)) l L B w →
    ∀ t ∈ Q.late s Q.α, ∀ u, V t u ≤ Q.C * lp (area n) Q.p (Q.late s Q.β) V
  harnack : ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s : ℝ},
    Angular s (s+Q.ℓ) w V →
    Super (tube n ×ˢ Icc s (s+Q.ℓ)) l L B 0 w →
    ∀ t ∈ Q.late s Q.η, ∀ u, lp (area n) Q.p (Ico s (s+Q.β * Q.ℓ)) V ≤ Q.D * V t u

theorem sphere_estimates (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L)
    (B : ℝ) (hT : 0 < T) (hU : 0 < U) {K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) :
    ∃ Q : Parameters, Q.U = U ∧ 2 * Q.ℓ ≤ T ∧ Q.K = K ∧ Q.B = A ∧
      SphereEstimates n l L B Q := by
  have hm := Nat.succ_pos n
  have hL' := hl.trans_le hL
  obtain ⟨p,C,R,H⟩ := harnack hm hl hL B
  obtain ⟨N,r,hN,hr,hNr,hr',hrR,hρ,_,ht⟩ := small_span hm hL' H.radius hT
  let d := length (n+1) L r
  let ℓ := span N d
  have hd : 0 < d := length_pos hm hL' hr
  have he : 8*d ≤ ℓ := span_lower _ hd
  have hℓ : 0 < ℓ := by linarith
  obtain ⟨M,hM,hmax⟩ :=
    H.maximum_on_interval (d := d) hL' H.exponent.1 (half_pos hd)
  obtain ⟨D,hD,hweak⟩ := H.angular hn hL' hr hr' hrR hρ hN hNr (show d = _ from rfl)
  let β := d / ℓ
  have hb : 0 < β := div_pos hd hℓ
  have hb' : β * ℓ = d := div_mul_cancel₀ _ hℓ.ne'
  have hwait : β * ℓ + 3 * √d ^ 2 ≤ (1 - 2*β) * ℓ := by
    rw [Real.sq_sqrt hd.le]
    linarith
  let Q : Parameters := ⟨ℓ,β/2,β,2*β,√d,p,M,D,K,A,U,hℓ,by positivity,by linarith,
    (div_lt_one hℓ).mpr (by linarith),by positivity,by
      unfold β
      rw [← mul_div_assoc,div_lt_one hℓ]
      linarith,
    by positivity,hwait,H.exponent.1,hM,hD,hK,hA,hU⟩

  refine ⟨Q,rfl,ht,rfl,rfl,?_,?_⟩
  · intro w V s hw hs t ht u
    have h₀ : s + Q.shift + d = s + Q.ℓ := by
      change s + (1 - β) * ℓ + d = s + ℓ
      linarith
    have h₁ : s + Q.shift + d/2 = s + (1-Q.α)*Q.ℓ := by
      change s + (1 - β) * ℓ + d/2 = s + (1-β/2)*ℓ
      linarith
    have hm' := hmax (w := w) (V := V) (s := s+Q.shift) (t := t)
    rw [h₀,h₁] at hm'
    exact hm' hw hs ht u
  · intro w V s hw hs t ht u
    have ht' : t ∈ Ico (s+(1-2*β)*ℓ) (s+ℓ) := ht
    change sphereMoment s (s+β * ℓ) p V ^ (1 / p) ≤ D * V t u
    rw [hb']
    exact hweak hw hs ⟨show s+ℓ-4*d ≤ t by linarith [ht'.1],ht'.2.le⟩ u

end ChristoffelMinkowski.Parabolic
