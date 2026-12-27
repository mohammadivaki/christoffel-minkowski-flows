module

public import ChristoffelMinkowski.Radii
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Scalar curvature estimates

For Lemmas 5.1–5.3 of Bryan, Ivaki and Scheuer, the geometric inputs are differential
inequalities at spatial extrema. We prove the scalar comparison argument and a
time-independent upper bound by estimating the product of the quotient in Lemma 5.2
and the elapsed time on each interval.
-/

@[expose] public section

open Set Filter Topology

namespace ChristoffelMinkowski.Curvature

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {a b B C c δ D Λ : ℝ} {w F : ℝ → X → ℝ}

/-- At a spatial maximum above the affine barrier, it suffices to bound the time
derivative by the slope of the barrier. -/
theorem affine_comparison (hab : a ≤ b)
    (hc : ContinuousOn (fun p : ℝ × X => w p.1 p.2) (Icc a b ×ˢ univ))
    (h₀ : ∀ x, w a x ≤ B)
    (hd : ∀ t ∈ Ioc a b, ∀ x, IsMaxOn (w t) univ x → B + C * (t - a) < w t x →
      ∃ d, HasDerivAt (fun s => w s x) d t ∧ d ≤ C) (x : X) :
    w b x ≤ B + C * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simpa using h₀ x
  by_contra! hbad
  have hsl : C < (w b x - B) / (b - a) :=
    (lt_div_iff₀ (sub_pos.mpr hlt)).mpr (by linarith)
  obtain ⟨m, hm, hm'⟩ := exists_between hsl
  let v (p : ℝ × X) := w p.1 p.2 - m * (p.1 - a)
  have hv : ContinuousOn v (Icc a b ×ˢ univ) :=
    hc.sub (((continuous_fst.sub continuous_const).const_mul m).continuousOn)
  have hx : B < v (b, x) := by
    change B < w b x - m * (b - a)
    linarith [(lt_div_iff₀ (sub_pos.mpr hlt)).mp hm']
  have hb : (b, x) ∈ Icc a b ×ˢ univ := ⟨⟨hlt.le, le_rfl⟩, mem_univ _⟩
  obtain ⟨⟨t, y⟩, ⟨ht, _⟩, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨_, hb⟩ hv
  change t ∈ Icc a b at ht
  have hy : B < w t y - m * (t - a) := hx.trans_le (hmax hb)
  have hat : a < t := ht.1.lt_of_ne (by
    rintro rfl
    simp only [sub_self, mul_zero, sub_zero] at hy
    exact hy.not_ge (h₀ y))
  have hs : IsMaxOn (w t) univ y := by
    intro z _
    have h : w t z - m * (t - a) ≤ w t y - m * (t - a) :=
      hmax (a := (t, z)) ⟨ht, mem_univ _⟩
    exact (sub_le_sub_iff_right _).mp h
  have hcross : B + C * (t - a) < w t y := by
    linarith [mul_lt_mul_of_pos_right hm (sub_pos.mpr hat)]
  obtain ⟨d, hder, hdC⟩ := hd t ⟨hat, ht.2⟩ y hs hcross
  have hvd : HasDerivAt (fun s => v (s, y)) (d - m) t := by
    have h := hder.sub (((hasDerivAt_id' t).sub_const a).const_mul m)
    rw [mul_one] at h
    exact h
  have hnonneg : 0 ≤ d - m := by
    apply ge_of_tendsto (hvd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
    filter_upwards [Ico_mem_nhdsLT hat] with s hst
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr
      (hmax (a := (s, y)) ⟨⟨hst.1, hst.2.le.trans ht.2⟩, mem_univ _⟩)) (sub_nonpos.mpr hst.2.le)
  exact hm.not_ge ((sub_nonneg.mp hnonneg).trans hdC)

/-- The squared distance estimate in Lemma 5.1. Here w is the squared distance to
the fixed center, and the differential inequality is required only at spatial minima. -/
theorem squared_distance_lower (hab : a ≤ b) (hΛ : 0 < Λ)
    (ht : b - a ≤ 6 * δ^2 / Λ)
    (hc : ContinuousOn (fun p : ℝ × X => w p.1 p.2) (Icc a b ×ˢ univ))
    (h₀ : ∀ x, (4 * δ)^2 ≤ w a x)
    (hd : ∀ t ∈ Ioc a b, ∀ x, IsMinOn (w t) univ x →
      ∃ d, HasDerivAt (fun s => w s x) d t ∧ -(2 * Λ) ≤ d) (x : X) :
    (2 * δ)^2 ≤ w b x := by
  have h : -w b x ≤ -(4 * δ)^2 + 2 * Λ * (b - a) := by
    refine affine_comparison (w := fun t y => -w t y) hab hc.neg
      (fun y => neg_le_neg (h₀ y)) ?_ x
    intro t ht' y hy _
    have hmin : IsMinOn (w t) univ y := fun _ hz => neg_le_neg_iff.mp (hy hz)
    obtain ⟨d, hder, hle⟩ := hd t ht' y hmin
    exact ⟨-d, hder.neg, neg_le.mp hle⟩
  linarith [(le_div_iff₀ hΛ).mp ht]

/-- The reciprocal speed estimate in Lemma 5.3 on a finite interval. -/
theorem speed_lower (hb : 0 ≤ b) (hpos : ∀ y, 0 < F b y)
    (hc : ContinuousOn (fun p : ℝ × X => 1 / F p.1 p.2) (Icc 0 b ×ˢ univ))
    (h₀ : ∀ x, 1 / F 0 x ≤ B)
    (hd : ∀ t ∈ Ioc 0 b, ∀ x, IsMaxOn (fun y => 1 / F t y) univ x →
      ∃ d, HasDerivAt (fun s => 1 / F s x) d t ∧ d ≤ C) (x : X) :
    1 / (B + C * b) ≤ F b x := by
  have h := affine_comparison (w := fun t y => 1 / F t y) hb hc h₀
    (C := C) (fun t ht y hy _ => hd t ht y hy) x
  rw [sub_zero] at h
  simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (hpos x)) h

/-- The contraction of the position vector and the spherical gradient of f
with the second fundamental form, expressed in a principal frame. -/
theorem drift_bound {n : ℕ} {x g κ : Fin n → ℝ} {G f : ℝ}
    (hκ : ∀ i, 0 ≤ κ i) (hcomp : ∀ i, κ i ≤ C * f)
    (hx : ∀ i, |x i| ≤ D) (hg : ∀ i, |g i| ≤ G) :
    (∑ i, x i * g i * κ i) ≤ (n * (D * G) * C) * f := by
  calc
    _ ≤ ∑ _ : Fin n, D * G * (C * f) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hd : 0 ≤ D := (abs_nonneg _).trans (hx i)
      have hG : 0 ≤ G := (abs_nonneg _).trans (hg i)
      have he : x i * g i ≤ D * G := by
        apply le_trans (le_abs_self _)
        rw [abs_mul]
        exact mul_le_mul (hx i) (hg i) (abs_nonneg _) hd
      exact mul_le_mul he (hcomp i) (hκ i) (mul_nonneg hd hG)
    _ = _ := by simp [mul_assoc]

/-- The two first order terms on page 2384 are estimated separately.
The quantity q is the support function minus δ and D is the contraction
of the linearization with the square of the shape operator. -/
theorem cubic_at_maximum {d q z f μ M g P : ℝ}
    (hδ : 0 < δ) (hq : δ ≤ q) (hz : 0 ≤ z) (hf : f = q * z)
    (hμ : 0 ≤ μ) (hM : μ ≤ M) (hc : 0 ≤ c) (hD : c * f^2 ≤ D)
    (hB : 0 ≤ B) (hP : P ≤ B * f) (hg : -g ≤ B * q * z^2)
    (hd : d ≤ -(δ / q) * D * z - μ / q * g + 2 * z^2 + μ / q^2 * f * P) :
    d ≤ -(δ^2 * c) * z^3 + (2 + 2 * M * B) * z^2 := by
  have hq₀ := hδ.trans_le hq
  rw [hf] at hD hP hd
  have hneg : δ^2 * c * z^3 ≤ δ / q * D * z := by
    calc
      _ = δ * δ * (c * z^3) := by ring
      _ ≤ δ * q * (c * z^3) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hδ.le) (by positivity)
      _ = δ / q * (c * (q * z)^2) * z := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD (div_pos hδ hq₀).le) hz
  have h₁ : μ / q * (-g) ≤ M * B * z^2 := by
    calc
      _ ≤ μ / q * (B * q * z^2) := mul_le_mul_of_nonneg_left hg (by positivity)
      _ = μ * B * z^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hB) (sq_nonneg _)
  have h₂ : μ / q^2 * (q * z) * P ≤ M * B * z^2 := by
    calc
      _ ≤ μ / q^2 * (q * z) * (B * (q * z)) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ = μ * B * z^2 := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM hB) (sq_nonneg _)
  linarith only [hd, hneg, h₁, h₂]

/-- At a maximum of Z the equation ∇Z = 0 bounds each component of ∇F.
The constant on page 2384 follows from a uniform upper bound for q. -/
theorem gradient_bound {κ z x dF q : ℝ} (hz : 0 ≤ z) (hκ : 0 ≤ κ)
    (hcomp : κ ≤ C * (q * z)) (hx : |x| ≤ D) (he : dF = z * x * κ) :
    |dF| ≤ D * C * q * z^2 := by
  rw [he, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg hκ]
  calc
    _ ≤ z * D * (C * (q * z)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx hz) hcomp hκ
        (mul_nonneg hz ((abs_nonneg _).trans hx))
    _ = _ := by ring

section PrincipalFrame

variable {n k : ℕ} {κ : Fin n → ℝ} {ε : ℝ}

/-- The trace estimate implies the time derivative bound at a spatial minimum
of the squared distance, as long as the center lies in the body. -/
theorem distance_rate_of_pinching (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i) {d μ f s : ℝ}
    (hμ : 0 ≤ μ) (hf : 0 ≤ f) (hs : 0 ≤ s)
    (hd : 2 * μ * f * s - 2 * fderiv ℝ (curvatureSpeed k) κ 1 ≤ d) :
    -(2 * ε⁻¹) ≤ d := by
  linarith only [hd, curvatureSpeed_trace_le hk hkn hκ hε hpin,
    mul_nonneg (mul_nonneg hμ hf) hs]

/-- At a spatial maximum of the reciprocal speed, the pinching estimate removes
the factor F⁻² from the differential inequality in Lemma 5.3. -/
theorem reciprocal_rate_of_pinching (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i)
    {d : ℝ} (hC : 0 ≤ C)
    (hd : d ≤ C / (curvatureSpeed k κ)^2 * fderiv ℝ (curvatureSpeed k) κ (fun i => (κ i)^2)) :
    d ≤ C * (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ := by
  have hf := curvatureSpeed_pos k hκ
  refine hd.trans ((mul_le_mul_of_nonneg_left
    (curvatureSpeed_square_bounds hk hkn hκ hε hpin).2 (by positivity)).trans_eq ?_)
  rw [mul_comm _ ((curvatureSpeed k κ)^2), ← mul_assoc, div_mul_cancel₀ _ (pow_pos hf _).ne']

/-- The cubic differential inequality at a spatial maximum of the quotient for
the speed in (1.8). The vectors x and g are the tangential components of the
position and of the spherical gradient of f. -/
theorem quotient_rate_of_pinching (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i)
    {d q z μ M G P : ℝ} {x g dF : Fin n → ℝ}
    (hδ : 0 < δ) (hq : δ ≤ q) (hz : z = curvatureSpeed k κ / q)
    (hμ : 0 ≤ μ) (hM : μ ≤ M) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hx : ∀ i, |x i| ≤ D) (hg : ∀ i, |g i| ≤ G)
    (hP : P = ∑ i, x i * g i * κ i) (hgrad : ∀ i, dF i = z * x i * κ i)
    (hd : d ≤ -(δ / q) * fderiv ℝ (curvatureSpeed k) κ (fun i => (κ i)^2) * z
      - μ / q * (∑ i, dF i * g i) + 2 * z^2 + μ / q^2 * curvatureSpeed k κ * P) :
    d ≤ -(δ^2 * ε) * z^3 +
      (2 + 2 * M * (n * (D * G) * (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)) * z^2 := by
  have hq₀ := hδ.trans_le hq
  have hF := curvatureSpeed_pos k hκ
  have hz₀ : 0 ≤ z := hz.symm ▸ (div_pos hF hq₀).le
  have hbin : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  refine cubic_at_maximum hδ hq hz₀ (((eq_div_iff hq₀.ne').mp hz).symm.trans (mul_comm z q)) hμ hM hε.le
    (curvatureSpeed_square_bounds hk hkn hκ hε hpin).1 (by positivity) ?_ ?_ hd
  · rw [hP]
    exact drift_bound (fun i => (hκ i).le)
      (fun i => (curvatureSpeed_comparison hk hkn hκ hε hpin i).2) hx hg
  · let K := (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹
    rw [← Finset.sum_neg_distrib]
    calc
      _ ≤ ∑ _ : Fin n, D * K * q * z^2 * G := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hcomp : κ i ≤ K * (q * z) := by
          rw [hz, mul_div_cancel₀ _ hq₀.ne']
          exact (curvatureSpeed_comparison hk hkn hκ hε hpin i).2
        have hdi := gradient_bound hz₀ (hκ i).le hcomp (hx i) (hgrad i)
        refine (neg_le_abs _).trans ?_
        rw [abs_mul]
        exact mul_le_mul hdi (hg i) (abs_nonneg _) ((abs_nonneg _).trans hdi)
      _ = _ := by simp [K]; ring

end PrincipalFrame

/-- Differential inequality at spatial maxima of the quotient Z in Lemma 5.2. -/
def CubicEstimate (Z : ℝ → X → ℝ) (a b c C : ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × X => Z p.1 p.2) (Icc a b ×ˢ univ) ∧
  ∀ t ∈ Ioc a b, ∀ x, IsMaxOn (Z t) univ x →
    ∃ d, HasDerivAt (fun s => Z s x) d t ∧ d ≤ -c * (Z t x)^3 + C * (Z t x)^2

variable {Z : ℝ → X → ℝ}

/-- The upper bound on the initial time interval depends on the initial quotient. -/
theorem quotient_initial (hab : a ≤ b) (hc : 0 < c)
    (hZ : CubicEstimate Z a b c C) (h₀ : ∀ x, Z a x ≤ B) (x : X) :
    Z b x ≤ max B (C / c) := by
  suffices Z b x ≤ max B (C / c) + 0 * (b - a) by simpa using this
  refine affine_comparison hab hZ.1 (fun y => (h₀ y).trans (le_max_left _ _)) ?_ x
  intro t ht y hy hcross
  simp only [zero_mul, add_zero, max_lt_iff] at hcross
  obtain ⟨d, hder, hle⟩ := hZ.2 t ht y hy
  refine ⟨d, hder, hle.trans ?_⟩
  have hz : C - c * Z t y ≤ 0 := sub_nonpos.mpr ((div_lt_iff₀' hc).mp hcross.2).le
  linarith only [mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg (Z t y))]

/-- At the end of any interval of positive length the quotient admits a bound
independent of its initial value. -/
theorem quotient_interior (hab : a < b) (hc : 0 < c)
    (hZ : CubicEstimate Z a b c C) (x : X) :
    Z b x ≤ max (1 / (b - a)) ((C + 1) / c) := by
  let L := max (1 / (b - a)) ((C + 1) / c)
  have hl : 0 < b - a := sub_pos.mpr hab
  have hL : 0 < L := (one_div_pos.mpr hl).trans_le (le_max_left _ _)
  have hone : 1 ≤ (b - a) * L := (div_le_iff₀' hl).mp (le_max_left _ _)
  let v := fun t y => (t - a) * Z t y
  have hv : ContinuousOn (fun p : ℝ × X => v p.1 p.2) (Icc a b ×ˢ univ) :=
    (continuous_fst.sub continuous_const).continuousOn.mul hZ.1
  have h₀ : ∀ y, v a y ≤ (b - a) * L := by
    intro y
    simpa [v] using zero_le_one.trans hone
  suffices v b x ≤ (b - a) * L + 0 * (b - a) by
    rw [zero_mul, add_zero] at this
    exact le_of_mul_le_mul_left this hl
  refine affine_comparison hab.le hv h₀ ?_ x
  intro t ht y hy hcross
  have hta : 0 < t - a := sub_pos.mpr ht.1
  rw [zero_mul, add_zero] at hcross
  change (b - a) * L < (t - a) * Z t y at hcross
  have hlarge : L < Z t y :=
    lt_of_mul_lt_mul_left ((mul_le_mul_of_nonneg_right
      (sub_le_sub ht.2 (le_refl a)) hL.le).trans_lt hcross) hta.le
  have hmax : IsMaxOn (Z t) univ y :=
    fun z hz => le_of_mul_le_mul_left (show (t - a) * Z t z ≤ (t - a) * Z t y from hy hz) hta
  obtain ⟨d, hder, hle⟩ := hZ.2 t ht y hmax
  have hd := ((hasDerivAt_id' t).sub_const a).mul hder
  rw [one_mul] at hd
  refine ⟨_, hd, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hle hta.le
  have h₂ := mul_le_mul_of_nonneg_right (hone.trans hcross.le) (hL.trans hlarge).le
  have h₃ := mul_le_mul_of_nonneg_right
    ((div_le_iff₀' hc).mp ((le_max_right _ _).trans hlarge.le))
    (mul_nonneg hta.le (sq_nonneg (Z t y)))
  linarith only [h₁, h₂, h₃]

/-- Uniform upper bound in Lemma 5.2. On each interval the support function
s may be measured from a different interior point. The constants c, C, δ, D
and the interval length τ are independent of the starting time. -/
theorem speed_upper {T τ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hc : 0 < c)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < F t x)
    (h₀ : ∀ x, F 0 x ≤ B)
    (hw : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v < T → v - u ≤ τ →
      ∃ s : ℝ → X → ℝ, (∀ t ∈ Icc u v, ∀ x, s t x - δ ∈ Icc δ D) ∧
        CubicEstimate (fun t x => F t x / (s t x - δ)) u v c C) :
    ∀ t ∈ Ico 0 T, ∀ x,
      F t x ≤ max (max (B / δ) (C / c)) (max (1 / τ) ((C + 1) / c)) * D := by
  intro t ht x
  let L := max (max (B / δ) (C / c)) (max (1 / τ) ((C + 1) / c))
  have hL : 0 < L := (one_div_pos.mpr hτ).trans_le
    ((le_max_left _ _).trans (le_max_right _ _))
  have hconvert (d : ℝ) (hd : d ∈ Icc δ D) (hz : F t x / d ≤ L) : F t x ≤ L * D :=
    ((div_le_iff₀ (hδ.trans_le hd.1)).mp hz).trans (mul_le_mul_of_nonneg_left hd.2 hL.le)
  rcases le_total t τ with hshort | hlong
  · obtain ⟨s, hs, hZ⟩ := hw 0 t le_rfl ht.1 ht.2 (by simpa using hshort)
    have hstart (y : X) : F 0 y / (s 0 y - δ) ≤ B / δ := by
      have hF := hpos 0 ⟨le_rfl, ht.1.trans_lt ht.2⟩ y
      exact (div_le_div_of_nonneg_left hF.le hδ (hs 0 ⟨le_rfl, ht.1⟩ y).1).trans
        (div_le_div_of_nonneg_right (h₀ y) hδ.le)
    exact hconvert _ (hs t ⟨ht.1, le_rfl⟩ x)
      ((quotient_initial ht.1 hc hZ hstart x).trans (le_max_left _ _))
  · have hlt : t - τ < t := sub_lt_self t hτ
    obtain ⟨s, hs, hZ⟩ := hw (t - τ) t (sub_nonneg.mpr hlong) hlt.le ht.2
      (by rw [sub_sub_cancel])
    have hquot := quotient_interior hlt hc hZ x
    rw [sub_sub_cancel] at hquot
    exact hconvert _ (hs t ⟨hlt.le, le_rfl⟩ x) (hquot.trans (le_max_right _ _))

end ChristoffelMinkowski.Curvature
