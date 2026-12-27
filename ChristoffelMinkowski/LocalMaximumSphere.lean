module

public import ChristoffelMinkowski.LocalMaximumCylinder
public import ChristoffelMinkowski.SphericalMaximum

/-!
# The maximum estimate for an arbitrary separation of the two intervals

At each time t we maximize the weighted power of the speed on a
backward interval of fixed length g. The constant depends on g and p
and on the ellipticity and drift bounds. Neither the initial time nor
the length of the larger interval enters the constant.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open Spherical Continuation Continuation.Radial

variable {m : ℕ} {l L B t s p q C D R ρ : ℝ}
variable {n : ℕ} {a b d T g : ℝ} {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ}
    {u : Directions n}

/-- Choose the radius for the time weight of order p while using
the same relative error as in the weak Harnack estimate of order q. -/
theorem Harnack.radius_for (H : Harnack m l L B q C R) (hp : 0 < p) :
    ∃ D > 0, ∃ ρ, SmallRadius m L R p D ρ ∧ scaleGap p D = scaleGap q C := by
  let D := 2 * 2 ^ q⁻¹ * C / (2 * 2 ^ p⁻¹)
  have hc := H.constant
  have hD : 0 < D := by unfold D; positivity
  have he : scaleGap p D = scaleGap q C := by
    unfold scaleGap D
    rw [mul_div_cancel₀ _ (by positivity)]
  have hl : Continuous (leftFactor m L) := by unfold leftFactor; fun_prop
  have ht : ∀ᶠ ρ in 𝓝 (0:ℝ), 0 < leftFactor m L ρ :=
    (hl.tendsto 0).eventually_const_lt (by simp [leftFactor])
  have hg : ∀ᶠ ρ in 𝓝 (0:ℝ), 1 < leftFactor m L ρ ^ (m+2) * scaleGap p D ^ p :=
    (((hl.pow (m+2)).mul (continuous_const (y := scaleGap p D ^ p))).tendsto 0).eventually_const_lt
      (by simpa [leftFactor] using Real.one_lt_rpow (scaleGap_gt _ hD) hp)
  have hs : ∀ᶠ ρ in 𝓝 (0:ℝ), 10 * √(m:ℝ) * ρ < 1 / 2 :=
    ((continuous_const.mul continuous_id).tendsto 0).eventually_lt_const (by simp)
  have h₀ : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,h₁,h₂,h₃,h₄⟩ :=
    (h₀.and ((ht.and (hg.and (hs.and (eventually_lt_nhds H.radius)))).filter_mono
      nhdsWithin_le_nhds)).exists
  exact ⟨D,hD,ρ,⟨hρ,h₄.le,h₃,h₁,h₂.le⟩,he⟩

theorem Harnack.weighted_maximum (H : Harnack (n+1) l L B q C R)
    (hL : 0 < L) (hp : 0 < p) (hD : 0 < D) (hgap : scaleGap p D = scaleGap q C)
    (hρ : SmallRadius (n+1) L R p D ρ)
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
  have ha (z) (hz : z ∈ Q) : w z.1 z.2 ≤ scaleGap q C * w u.val b := by
    obtain ⟨hx,hy,ha⟩ := hρ.inside hL hb' u hz
    have hz' : z.2 ∈ Icc s (s+d) := ⟨hy.1.le,hy.2.trans hb''.2⟩
    have hn : z.1 ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1 / 2).trans hx.1)
    rw [hw.value _ hz' _ hn,hw.on_sphere hb'']
    rw [← hgap]
    exact hρ.upper hp hD hb.1 ha (hw.nonneg _ hz' _) hu.le
      (hmx z.2 ⟨hy.1.le,hy.2.trans hb.2⟩ _)

  have he := hw.on_sphere hb'' u
  have hc := H.center_le_power hm hL hp hr hr' (hs.mono hq) (he.symm ▸ hu) ha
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

/-- The local maximum principle in the sphere coordinates of (6.5).
The right endpoint may lie outside the chart. -/
theorem Harnack.maximum_lp (H : Harnack (n+1) l L B q C R) (hL : 0 < L)
    (hp : 0 < p) (hg : 0 < g) :
    ∃ M > 0, ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s T : ℝ},
      (∀ r ∈ Ico s T, Angular r r w V) →
      Subsolution (tube n ×ˢ Ioo s T) l L B w →
      IntegrableOn (fun z : ℝ × Directions n => V z.1 z.2 ^ p)
        (Ico s T ×ˢ univ) (volume.prod (area n)) →
      ∀ t ∈ Ico (s+g) T, ∀ u, V t u ≤ M * sphereMoment s T p V ^ (1 / p) := by
  obtain ⟨D,hD,ρ,hρ,hgap⟩ := H.radius_for hp
  have htau := parabolicTimeScale_pos (Nat.succ_pos n) hL
  have hG : 0 < powerGain n L ρ := mul_pos (pow_pos hρ.pos _) htau
  have hc : 0 < powerCost n p := mul_pos (by positivity)
    (shellFactor_pos _ (by norm_num) (by norm_num))
  let e := min g (1/2)
  have he : 0 < e := lt_min hg (by norm_num)
  let F := powerGain n L ρ * e^(n+1+2)
  have hF : 0 < F := by unfold F; positivity
  let K := powerCost n p / F
  have hk : 0 < K := div_pos hc hF
  refine ⟨K ^ (1/p),by positivity,?_⟩
  intro w V s T hw hs hi t ht u
  have hn (r) (hr : r ∈ Ico s T) (y) := (hw r hr).nonneg r ⟨le_rfl,le_rfl⟩ y
  have hV : 0 ≤ sphereMoment s T p V := by
    apply setIntegral_nonneg (measurableSet_Ico.prod MeasurableSet.univ)
    exact fun z hz => Real.rpow_nonneg (hn _ hz.1 _) _
  rcases le_or_gt (V t u) 0 with hu | hu
  · exact hu.trans (by positivity)
  let a := t-e
  let d := e + min e ((T-t)/2)
  have hmin := lt_min he (half_pos (sub_pos.mpr ht.2))
  have hd : 0 < d := add_pos he hmin
  have hd' : d ≤ 2*e := by unfold d; linarith [min_le_left e ((T-t)/2)]
  have h₁ : s ≤ a := by unfold a; linarith [ht.1,show e ≤ g from min_le_left _ _]
  have h₂ : a+d < T := by unfold a d; linarith [ht.2,min_le_right e ((T-t)/2)]
  have hJ : Icc a (a+d) ⊆ Ico s T := fun _ h => ⟨h₁.trans h.1,h.2.trans_lt h₂⟩
  have hw' : Angular a (a+d) w V :=
    ⟨fun r hr => (hw r (hJ hr)).smooth r ⟨le_rfl,le_rfl⟩,
      fun r hr => (hw r (hJ hr)).value r ⟨le_rfl,le_rfl⟩,
      fun r hr => hn r (hJ hr)⟩
  have hs' := hs.mono (prod_mono Subset.rfl (Ioo_subset_Ioo h₁ h₂.le))
  have ht' : t ∈ Ico (a+d/2) (a+d) := by
    constructor
    · unfold a; linarith
    · unfold a d; linarith
  obtain ⟨b,hb,y,hy,hm⟩ := hw'.max_power hp hd ht' hu
  have hmax := H.weighted_maximum hL hp hD hgap hρ hw' hs'
    (by linarith [show e ≤ 1/2 from min_le_right _ _]) ht'.2 hb hy hm
  have hi' : sphereMoment a (a+d) p V ≤ sphereMoment s T p V := by
    refine setIntegral_mono_set hi ?_
      (Eventually.of_forall (prod_mono (Ico_subset_Icc_self.trans hJ) Subset.rfl))
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod MeasurableSet.univ)] with z hz
    exact Real.rpow_nonneg (hn _ hz.1 _) _
  have hv : V t u ^ p ≤ K * sphereMoment s T p V := by
    unfold K F
    rw [div_mul_eq_mul_div,le_div_iff₀ hF,mul_comm (V t u ^ p),mul_assoc]
    have h' := hm t ⟨by unfold a; linarith,le_rfl⟩ u
    rw [weightedPower,show t-a=e by unfold a; ring] at h'
    exact (mul_le_mul_of_nonneg_left h' hG.le).trans
      (hmax.trans (mul_le_mul_of_nonneg_left hi' hc.le))
  have hu' := Real.rpow_le_rpow (Real.rpow_nonneg hu.le _) hv (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul hu.le,mul_one_div_cancel hp.ne',Real.rpow_one,Real.mul_rpow hk.le hV] at hu'

/-- On a closed chart the power is integrable by continuity. In
particular, the estimate applies with g = d/2 on the averaging window
used with the weak Harnack inequality in Lemma 6.4. -/
theorem Harnack.maximum_on_interval (H : Harnack (n+1) l L B q C R)
    (hL : 0 < L) (hp : 0 < p) (hg : 0 < g) :
    ∃ M > 0, ∀ {w : Ambient n → ℝ → ℝ} {V : ℝ → Directions n → ℝ} {s t : ℝ},
      Angular s (s+d) w V → Subsolution (tube n ×ˢ Ioo s (s+d)) l L B w →
      t ∈ Ico (s+g) (s+d) → ∀ u, V t u ≤ M * sphereMoment s (s+d) p V ^ (1 / p) := by
  obtain ⟨M,hM,hm⟩ := H.maximum_lp hL hp hg
  refine ⟨M,hM,?_⟩
  intro w V s t hw hs ht
  have hc := hw.cont.rpow_const (p := p) (fun _ _ => Or.inr hp.le)
  have hi := (hc.integrableOn_compact (μ := volume.prod (area n))
    (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ico_subset_Icc_self Subset.rfl)
  refine hm ?_ hs hi t ht
  intro r hr
  have h : Icc r r ⊆ Icc s (s+d) := Icc_subset_Icc hr.1 hr.2.le
  exact ⟨fun y hy => hw.smooth y (h hy),fun y hy => hw.value y (h hy),
    fun y hy => hw.nonneg y (h hy)⟩

end ChristoffelMinkowski.Parabolic
