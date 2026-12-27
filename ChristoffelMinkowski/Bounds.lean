module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import ChristoffelMinkowski.Radii
public import ChristoffelMinkowski.Speed

/-!
# Bounds for the global term

For Lemma 4.3 we assume the curvature pinching in Proposition 3.1 and bounds on the
integrals of the elementary symmetric polynomials of degrees k and k − 1.
-/

public section

open MeasureTheory

namespace ChristoffelMinkowski

variable {n k : ℕ} {X : Type*} [MeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]

/-- Jensen's inequality for the numerator in (1.4), including the endpoint k = 1. -/
theorem integral_rpow_le [NeZero ω] (hk : 0 < k) {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hi : Integrable p ω) (he : Integrable (fun x => p x ^ (((k : ℝ) - 1) / k)) ω) :
    (∫ x, p x ^ (((k : ℝ) - 1) / k) ∂ω) ≤
      (∫ x, p x ∂ω) ^ (((k : ℝ) - 1) / k) * (ω.real Set.univ) ^ ((1 : ℝ) / k) := by
  have hm : 0 < ω.real Set.univ := measureReal_univ_pos
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let e := ((k : ℝ) - 1) / k
  have h₀ : 0 ≤ e :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_of_lt hk)) hk'.le
  have h₁ : e ≤ 1 := (div_le_one hk').mpr (sub_le_self _ zero_le_one)
  have hc : 1 - e = (1 : ℝ) / k := by
    unfold e
    rw [sub_div, div_self hk'.ne', sub_sub_cancel]
  have h := (Real.concaveOn_rpow h₀ h₁).le_map_average
    (Real.continuous_rpow_const h₀).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hp) hi he
  simp only [average_eq, smul_eq_mul, inv_mul_eq_div] at h
  rw [div_le_iff₀ hm, Real.div_rpow (integral_nonneg hp) hm.le,
    div_mul_eq_mul_div, mul_div_assoc] at h
  rw [← hc, Real.rpow_sub hm, Real.rpow_one]
  exact h

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [NeZero ω]
  {ε : ℝ} {r : X → Fin n → ℝ} {φ : X → ℝ}

omit [MeasurableSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem positive_pk (hkn : k ≤ n) (hc : Continuous r) (hr : ∀ x i, 0 < r x i) :
    Positive (fun x => pk k (r x)) :=
  ⟨(continuous_pk k).comp hc, fun x => pk_pos hkn (hr x)⟩

/-- The two inequalities for the numerator in the proof of Lemma 4.3. -/
theorem numerator_bounds (hk : 0 < k) (hkn : k ≤ n) (hc : Continuous r)
    (hr : ∀ x i, 0 < r x i) (hε : 0 < ε)
    (hpin : ∀ x i, ε * (∑ j, (r x j)⁻¹) ≤ (r x i)⁻¹) :
    (ε ^ (k - 1) / (n.choose (k - 1) : ℝ)) * (∫ x, pk (k - 1) (r x) ∂ω) ≤
      (∫ x, (pk k (r x)) ^ (((k : ℝ) - 1) / k) ∂ω) ∧
    (∫ x, (pk k (r x)) ^ (((k : ℝ) - 1) / k) ∂ω) ≤
      (∫ x, pk k (r x) ∂ω) ^ (((k : ℝ) - 1) / k) * (ω.real Set.univ) ^ ((1 : ℝ) / k) := by
  have hp := positive_pk hkn hc hr
  have hi := integrable_cont ω (hp.power (((k : ℝ) - 1) / k)).cont
  constructor
  · rw [← integral_const_mul]
    exact integral_mono ((integrable_cont ω ((continuous_pk (k - 1)).comp hc)).const_mul _) hi
      fun x => pk_prev_le_of_pinching hk hkn (hr x) hε (hpin x)
  · exact integral_rpow_le ω hk (fun x => (hp.pos x).le) (integrable_cont ω hp.cont) hi

/-- Explicit bounds for μ in terms of bounds for f, the pinching constant,
and three bounds for the integrals of the symmetric polynomials. -/
theorem multiplier_bounds (hk : 0 < k) (hkn : k ≤ n) (hc : Continuous r)
    (hr : ∀ x i, 0 < r x i) (hε : 0 < ε)
    (hpin : ∀ x i, ε * (∑ j, (r x j)⁻¹) ≤ (r x i)⁻¹)
    (hφ : Positive φ) {a b L U P : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ x, a ≤ φ x ^ (-(1 : ℝ) / k) ∧ φ x ^ (-(1 : ℝ) / k) ≤ b)
    (hL : 0 < L) (hl : L ≤ ∫ x, pk k (r x) ∂ω) (hu : (∫ x, pk k (r x) ∂ω) ≤ U)
    (hprev : P ≤ ∫ x, pk (k - 1) (r x) ∂ω) :
    ((ε ^ (k - 1) / (n.choose (k - 1) : ℝ)) * P) / (b * U) ≤
      multiplier ω k (fun x => pk k (r x)) φ ∧
    multiplier ω k (fun x => pk k (r x)) φ ≤
      (U ^ (((k : ℝ) - 1) / k) * (ω.real Set.univ) ^ ((1 : ℝ) / k)) / (a * L) := by
  have hp := positive_pk hkn hc hr
  have hi := integrable_cont ω hp.cont
  have hd := integrable_cont ω ((hφ.power (-(1 : ℝ) / k)).mul hp).cont
  have hdl := integral_mono (hi.const_mul a) hd
    (fun x => mul_le_mul_of_nonneg_right (hf x).1 (hp.pos x).le)
  have hdu := integral_mono hd (hi.const_mul b)
    (fun x => mul_le_mul_of_nonneg_right (hf x).2 (hp.pos x).le)
  rw [integral_const_mul] at hdl hdu
  have hl' := (mul_le_mul_of_nonneg_left hl ha.le).trans hdl
  have hu' := hdu.trans (mul_le_mul_of_nonneg_left hu hb.le)
  obtain ⟨hnl, hnu⟩ := numerator_bounds ω hk hkn hc hr hε hpin
  have he : 0 ≤ ((k : ℝ) - 1) / k :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.one_le_of_lt hk)) (Nat.cast_nonneg k)
  have hnum := integral_nonneg (μ := ω) (f := fun x => (pk k (r x)) ^ (((k : ℝ) - 1) / k))
    (fun x => Real.rpow_nonneg (hp.pos x).le _)
  unfold multiplier
  constructor
  · refine div_le_div₀ hnum (le_trans ?_ hnl) ((mul_pos ha hL).trans_le hl') hu'
    exact mul_le_mul_of_nonneg_left hprev (div_nonneg (pow_nonneg hε.le _) (Nat.cast_nonneg _))
  · have hbnd := hnu.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hL.le.trans hl) hu he)
      (Real.rpow_nonneg (measureReal_univ_pos (μ := ω)).le _))
    exact div_le_div₀ (hnum.trans hbnd) hbnd (mul_pos ha hL) hl'

/-- Uniform version of Lemma 4.3 conditional on Proposition 3.1 and the three integral
bounds from mixed volume comparison. The index set can be any interval of existence. -/
theorem multiplier_uniform_bounds [Nonempty X] {T : Type*} {R : T → X → Fin n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hc : ∀ t, Continuous (R t))
    (hr : ∀ t x i, 0 < R t x i) (hε : 0 < ε)
    (hpin : ∀ t x i, ε * (∑ j, (R t x j)⁻¹) ≤ (R t x i)⁻¹)
    (hφ : Positive φ) {L U P : ℝ} (hL : 0 < L) (hU : 0 < U) (hP : 0 < P)
    (hl : ∀ t, L ≤ ∫ x, pk k (R t x) ∂ω) (hu : ∀ t, (∫ x, pk k (R t x) ∂ω) ≤ U)
    (hprev : ∀ t, P ≤ ∫ x, pk (k - 1) (R t x) ∂ω) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t,
      c ≤ multiplier ω k (fun x => pk k (R t x)) φ ∧
      multiplier ω k (fun x => pk k (R t x)) φ ≤ C := by
  have hf := hφ.power (-(1 : ℝ) / k)
  obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.cont.continuousOn
  obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.cont.continuousOn
  have hchoose : 0 < (n.choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans hkn))
  refine ⟨_, _, ?_, ?_, fun t => multiplier_bounds ω hk hkn (hc t) (hr t) hε
    (hpin t) hφ (hf.pos x) (hf.pos y) (fun u =>
      ⟨hmin (Set.mem_univ u), hmax (Set.mem_univ u)⟩) hL (hl t) (hu t) (hprev t)⟩
  · exact div_pos (mul_pos (div_pos (pow_pos hε _) hchoose) hP) (mul_pos (hf.pos y) hU)
  · exact div_pos (mul_pos (Real.rpow_pos_of_pos hU _)
      (Real.rpow_pos_of_pos measureReal_univ_pos _)) (mul_pos (hf.pos x) hL)

end ChristoffelMinkowski
