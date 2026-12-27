module

public import ChristoffelMinkowski.MaximumRadius

/-!
# The local maximum principle on the sphere

The integration interval in (6.5) has length d. We use its second
half for the pointwise upper bound.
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

variable {ρ : ℝ} {u : Directions n}

def weightedPower (s p : ℝ) (V : ℝ → Directions n → ℝ) (q : ℝ × Directions n) :=
  (q.1-s) ^ (n+1+2) * V q.1 q.2 ^ p

theorem Angular.max_power (hw : Angular s (s+d) w V) (hp : 0 < p) (hd : 0 < d)
    (ht : t ∈ Ico (s+d/2) (s+d)) (hu : 0 < V t u) :
    ∃ b ∈ Ioc s t, ∃ y : Directions n, 0 < V b y ∧
      ∀ a ∈ Icc s t, ∀ z, weightedPower s p V (a,z) ≤ weightedPower s p V (b,y) := by
  let K := Icc s t ×ˢ (univ : Set (Directions n))
  have hs : s < t := by linarith [ht.1]
  have hx : (t,u) ∈ K := ⟨⟨hs.le,le_rfl⟩,mem_univ _⟩
  have hc : ContinuousOn (weightedPower s p V) K :=
    ((continuous_fst.sub continuous_const).pow _).continuousOn.mul
      ((hw.cont.mono (prod_mono (Icc_subset_Icc_right ht.2.le) Subset.rfl)).rpow_const
        fun _ _ => Or.inr hp.le)
  obtain ⟨⟨b,y⟩,hb,h⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_,hx⟩ hc
  have hh : 0 < weightedPower s p V (b,y) := lt_of_lt_of_le
    (show 0 < weightedPower s p V (t,u) from
      mul_pos (pow_pos (sub_pos.mpr hs) _) (Real.rpow_pos_of_pos hu _)) (h hx)
  have hb' : b ∈ Icc s t := hb.1
  have hv := hw.nonneg b ⟨hb'.1,hb'.2.trans ht.2.le⟩ y
  refine ⟨b,⟨hb'.1.lt_of_ne ?_,hb'.2⟩,y,hv.lt_of_ne ?_,fun _ ha _ => h ⟨ha,mem_univ _⟩⟩
  · intro he
    simp [weightedPower,he] at hh
  · intro he
    simp [weightedPower,← he,Real.zero_rpow hp.ne'] at hh

def powerCost (n : ℕ) (p : ℝ) := (2 * 2 ^ p⁻¹) ^ p * shellFactor n (1/2) 2

def powerGain (n : ℕ) (L ρ : ℝ) := ρ ^ (n+1+2) * parabolicTimeScale (n+1) L

theorem Harnack.power_le (H : Harnack (n+1) l L B p C R) (hL : 0 < L)
    (hρ : SmallRadius (n+1) L R p C ρ)
    (hw : Angular s (s+d) w V) (hs : Subsolution (tube n ×ˢ Ioo s (s+d)) l L B w)
    (hd : d ≤ 1) (ht : t < s+d) (hb : b ∈ Ioc s t) (hu : 0 < V b u)
    (hmx : ∀ a ∈ Icc s t, ∀ z, weightedPower s p V (a,z) ≤ weightedPower s p V (b,u)) :
    powerGain n L ρ * weightedPower s p V (b,u) ≤ powerCost n p * sphereMoment s (s+d) p V := by
  let r := ρ * (b-s)
  have hr : 0 < r := mul_pos hρ.pos (sub_pos.mpr hb.1)
  have hb' : b ∈ Ioc s (s+1) := ⟨hb.1,by linarith [hb.2]⟩
  have hb'' : b ∈ Icc s (s+d) := ⟨hb.1.le, hb.2.trans ht.le⟩
  have hr' : r ≤ R := (mul_le_of_le_one_right hρ.pos.le (show b-s ≤ 1 by linarith [hb'.2])).trans hρ.radius
  let Q := parabolicCylinder (n+1) L u.val b r
  have hq : Q ⊆ tube n ×ˢ Ioo s (s+d) := by
    intro z hz
    obtain ⟨hx,hy,_⟩ := hρ.inside hL hb' u hz
    exact ⟨hx,hy.1,hy.2.trans_lt (hb.2.trans_lt ht)⟩
  have hm := Nat.succ_pos n
  have hp := H.exponent.1
  have ha (z) (hz : z ∈ Q) : w z.1 z.2 ≤ scaleGap p C * w u.val b := by
    obtain ⟨hx,hy,ha⟩ := hρ.inside hL hb' u hz
    have hz' : z.2 ∈ Icc s (s+d) := ⟨hy.1.le,hy.2.trans hb''.2⟩
    have hn : z.1 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1 / 2).trans hx.1)
    rw [hw.value _ hz' _ hn,hw.on_sphere hb'']
    exact hρ.upper hp H.constant hb.1 ha (hw.nonneg _ hz' _) hu.le
      (hmx z.2 ⟨hy.1.le,hy.2.trans hb.2⟩ _)

  have he := hw.on_sphere hb'' u
  have hc := H.center_le hm hL hr hr' (hs.mono hq) (he.symm ▸ hu) ha
  have hv : moment (bottom L u.val b r) p w ≤ shellFactor n (1/2) 2 * sphereMoment s (s+d) p V := by
    have h₀ : (0:ℝ) < 1 / 2 := by norm_num
    rw [← hw.moment_eq hp h₀ (by norm_num) le_rfl]
    refine setIntegral_mono_set (hw.integrable hp h₀ le_rfl) ?_ (Eventually.of_forall ?_)
    · filter_upwards [ae_restrict_mem ((measurable_shell n (1/2) 2).prod measurableSet_Ico)] with z hz
      have ht' : z.2 ∈ Icc s (s+d) := ⟨hz.2.1,hz.2.2.le⟩
      change 0 ≤ w z.1 z.2 ^ p
      rw [hw.value z.2 ht' _ (shell_ne h₀ hz.1)]
      exact Real.rpow_nonneg (hw.nonneg _ ht' _) _
    · intro z hz
      obtain ⟨hx,hy⟩ := hq (parabolicBottomCylinder_subset hm hL u.val hr hz)
      exact ⟨⟨hx.1.le,hx.2⟩,hy.1.le,hy.2⟩
  rw [he] at hc
  unfold powerCost
  rw [mul_assoc]
  refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
  simp only [powerGain,weightedPower,r,mul_pow]
  exact le_of_eq (by ring)


theorem Harnack.maximum (H : Harnack (n+1) l L B p C R) (hL : 0 < L)
    (hd : d ∈ Ioc (0:ℝ) 1) :
    ∃ M > 0, ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s t : ℝ},
      Angular s (s+d) w V → Subsolution (tube n ×ˢ Ioo s (s+d)) l L B w →
      t ∈ Ico (s+d/2) (s+d) → ∀ u, V t u ≤ M * sphereMoment s (s+d) p V ^ (1 / p) := by
  obtain ⟨ρ,hρ⟩ := H.small
  have htau := parabolicTimeScale_pos (Nat.succ_pos n) hL
  have hg : 0 < powerGain n L ρ := mul_pos (pow_pos hρ.pos _) htau
  have hc : 0 < powerCost n p := mul_pos (by positivity)
    (shellFactor_pos _ (by norm_num) (by norm_num))
  let F := powerGain n L ρ * (d/2)^(n+1+2)
  have hd' := hd.1
  have hF : 0 < F := by unfold F; positivity
  let K := powerCost n p / F
  have hk : 0 < K := div_pos hc hF
  have hp := H.exponent.1
  refine ⟨K ^ (1/p),by positivity,?_⟩
  intro w V s t hw hs ht u
  have hV := hw.moment_nonneg hp (le_refl (s+d))
  rcases le_or_gt (V t u) 0 with hu | hu
  · exact hu.trans (by positivity)
  obtain ⟨b,hb,y,hy,hm⟩ := hw.max_power hp hd.1 ht hu
  have he := H.power_le hL hρ hw hs hd.2 ht.2 hb hy hm
  have hv : V t u ^ p ≤ K * sphereMoment s (s+d) p V := by
    unfold K F
    rw [div_mul_eq_mul_div,le_div_iff₀ hF,mul_comm (V t u ^ p),mul_assoc]
    have h' := hm t ⟨by linarith [ht.1],le_rfl⟩ u
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_left _ hg.le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ d/2)
      (by linarith [ht.1] : d/2 ≤ t-s) _) (Real.rpow_nonneg hu.le p)).trans h'
  have hu' := Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) hv (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hu.le,mul_one_div_cancel hp.ne',Real.rpow_one,Real.mul_rpow hk.le hV] at hu'

end ChristoffelMinkowski.Parabolic
