module

public import ChristoffelMinkowski.Comparison
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The uniform lower bound for the speed in Lemma 6.4

The spatial operator in (6.2) acts on each time slice in a fixed radial chart.
We take the local maximum principle and the weak Harnack inequality after
covering the sphere as explicit analytic hypotheses. We shift the second time
interval inside the same chart. Thus the two integrals involve the same
spatial measure, even if the radial parametrization changes between charts.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace ChristoffelMinkowski.LowerSpeed

variable {X : Type*}

/-- The operator in Lemma 6.4, with A the spatial second and first order terms. -/
def L₀ (A : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (F : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  -deriv (fun r => F r x) t + A t (F t) x

def weighted (a s : ℝ) (F : ℝ → X → ℝ) (t : ℝ) (x : X) : ℝ :=
  Real.exp (a * (t - s)) * F t x

variable {A : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ)} {F : ℝ → X → ℝ} {t s a : ℝ} {x : X}

theorem L₀_weighted (A : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (a s : ℝ)
    (hd : DifferentiableAt ℝ (fun r => F r x) t) :
    L₀ A (weighted a s F) t x = Real.exp (a * (t - s)) * (L₀ A F t x - a * F t x) := by
  have he := (((hasDerivAt_id' t).sub_const s).const_mul a).exp
  rw [mul_one] at he
  have h := he.mul hd.hasDerivAt
  have ht : deriv (fun r => weighted a s F r x) t =
      Real.exp (a * (t - s)) * a * F t x +
        Real.exp (a * (t - s)) * deriv (fun r => F r x) t := h.deriv
  have hx : weighted a s F t = Real.exp (a * (t - s)) • F t := rfl
  unfold L₀
  rw [ht, hx, map_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The order zero terms in (6.2). Here K controls the contraction of the
linearization with the square of the shape operator, B bounds the multiplier
times the norm of the spherical Hessian of f plus f times the metric, and
U bounds the speed. -/
theorem operator_bound {f d₁ d₂ K B U : ℝ}
    (hf : 0 ≤ f) (hU : f ≤ U) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (h₁ : 0 ≤ d₁) (hsq : d₁ ≤ K * f^2) (h₂ : |d₂| ≤ B * d₁) :
    |-d₁ * f - d₂| ≤ K * U * (U + B) * f := by
  calc
    _ ≤ |-d₁ * f| + |d₂| := abs_sub _ _
    _ ≤ d₁ * U + B * d₁ := by
      rw [abs_mul, abs_neg, abs_of_nonneg h₁, abs_of_nonneg hf]
      exact add_le_add (mul_le_mul_of_nonneg_left hU h₁) h₂
    _ = d₁ * (U + B) := by ring
    _ ≤ K * (U * f) * (U + B) := by
      apply mul_le_mul_of_nonneg_right _ (add_nonneg (hf.trans hU) hB)
      have h : f^2 ≤ U * f := by rw [sq]; exact mul_le_mul_of_nonneg_right hU hf
      exact hsq.trans (mul_le_mul_of_nonneg_left h hK)
    _ = _ := by ring

/-- Pointwise control of d₂ by d₁ in a principal frame. The entries of q are
the diagonal values of the spherical Hessian of f plus f times the metric. -/
theorem anisotropy_bound {n : ℕ} {w q : Fin n → ℝ} {μ M H : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hμ : 0 ≤ μ) (hm : μ ≤ M) (hq : ∀ i, |q i| ≤ H) :
    |-μ * (∑ i, w i * q i)| ≤ M * H * ∑ i, w i := by
  rw [abs_mul, abs_neg, abs_of_nonneg hμ]
  calc
    _ ≤ M * ∑ i, |w i * q i| :=
      mul_le_mul hm (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (hμ.trans hm)
    _ ≤ M * ∑ i, H * w i := by
      apply mul_le_mul_of_nonneg_left _ (hμ.trans hm)
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hw i), mul_comm]
      exact mul_le_mul_of_nonneg_right (hq i) (hw i)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- In a principal frame w i is the i-th summand of d₁ in (6.2). -/
def diagonalWeight {n : ℕ} (k : ℕ) (κ : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ (curvatureSpeed k) κ (Pi.single i ((κ i)^2))

/-- The order zero bounds required by the chart follow from pinching,
a multiplier bound, and an upper bound on the anisotropy in unit directions. -/
theorem evolution_of_pinching {n k : ℕ} {κ q : Fin n → ℝ} {μ M H ε f L : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i) (hε : 0 < ε)
    (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i) (hf : f = curvatureSpeed k κ)
    (hμ : 0 ≤ μ) (hm : μ ≤ M) (hq : ∀ i, |q i| ≤ H)
    (he : L = -(∑ i, diagonalWeight k κ i) * f + μ * (∑ i, diagonalWeight k κ i * q i)) :
    ∃ d₁ d₂ : ℝ, L = -d₁ * f - d₂ ∧ 0 ≤ d₁ ∧
      d₁ ≤ (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * f^2 ∧ |d₂| ≤ M * H * d₁ := by
  have hw (i : Fin n) : 0 ≤ diagonalWeight k κ i := by
    have h : (0 : Fin n → ℝ) ≤ Pi.single i ((κ i)^2) := by
      intro j
      simp only [Pi.zero_apply, Pi.single_apply]
      split
      · exact sq_nonneg _
      · exact le_rfl
    simpa only [diagonalWeight, map_zero] using monotone_fderiv_curvatureSpeed hkn hκ h
  have hs : ∑ i, diagonalWeight k κ i =
      fderiv ℝ (curvatureSpeed k) κ (fun i => (κ i)^2) := by
    unfold diagonalWeight
    rw [← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨∑ i, diagonalWeight k κ i, -μ * (∑ i, diagonalWeight k κ i * q i),
    ?_, Finset.sum_nonneg (fun i _ => hw i), ?_, anisotropy_bound hw hμ hm hq⟩
  · rw [he]
    ring
  · rw [hs, hf]
    exact (curvatureSpeed_square_bounds hk hkn hκ hε hpin).2

/-- Each radial chart lasts for twice the common length ℓ. The fractions α
and β specify the two intervals in (6.5), η the final Harnack interval.
The bound on the waiting time is expressed in terms of the cylinder radius R. -/
structure Parameters where
  ℓ : ℝ
  α : ℝ
  β : ℝ
  η : ℝ
  R : ℝ
  p : ℝ
  C : ℝ
  D : ℝ
  K : ℝ
  B : ℝ
  U : ℝ
  length_pos : 0 < ℓ
  alpha_pos : 0 < α
  alpha_lt : α < β
  beta_lt : β < 1
  eta_pos : 0 < η
  eta_lt : η < 1
  radius_pos : 0 < R
  waiting : β * ℓ + 3 * R^2 ≤ (1 - η) * ℓ
  exponent_pos : 0 < p
  maximum_pos : 0 < C
  harnack_pos : 0 < D
  square_nonneg : 0 ≤ K
  anisotropy_nonneg : 0 ≤ B
  speed_pos : 0 < U

namespace Parameters

variable (P : Parameters)

def γ := P.K * P.U * (P.U + P.B)
def shift := (1 - P.β) * P.ℓ
def delay := P.shift + (1 - P.η) * P.ℓ
def late (s α : ℝ) := Ico (s + (1 - α) * P.ℓ) (s + P.ℓ)

theorem gamma_nonneg : 0 ≤ P.γ :=
  mul_nonneg (mul_nonneg P.square_nonneg P.speed_pos.le)
    (add_nonneg P.speed_pos.le P.anisotropy_nonneg)

theorem shift_pos : 0 < P.shift := mul_pos (sub_pos.mpr P.beta_lt) P.length_pos

theorem shift_lt : P.shift < P.ℓ := by
  unfold shift
  have h := mul_pos (P.alpha_pos.trans P.alpha_lt) P.length_pos
  linarith

theorem delay_pos : 0 < P.delay :=
  add_pos P.shift_pos (mul_pos (sub_pos.mpr P.eta_lt) P.length_pos)

theorem delay_lt : P.delay < 2 * P.ℓ := by
  unfold delay
  linarith [P.shift_lt, mul_pos P.eta_pos P.length_pos]

/-- The earlier Harnack interval and the larger integration interval of (6.5)
coincide exactly. -/
theorem overlap (s : ℝ) :
    Ico (s + P.shift) (s + P.shift + P.β * P.ℓ) = P.late s P.β := by
  unfold late shift
  rw [show s + (1 - P.β) * P.ℓ + P.β * P.ℓ = s + P.ℓ by ring]

/-- The comparison factor depends only on the common chart parameters. -/
def factor : ℝ :=
  Real.exp (P.γ * P.ℓ) * P.C * P.D * Real.exp (P.γ * P.ℓ)

theorem factor_pos : 0 < P.factor :=
  mul_pos (mul_pos (mul_pos (Real.exp_pos _) P.maximum_pos) P.harnack_pos) (Real.exp_pos _)

end Parameters

variable [MeasurableSpace X] (ω : Measure X)

/-- The space-time Lᵖ expression, also for 0 < p < 1. -/
def lp (p : ℝ) (I : Set ℝ) (V : ℝ → X → ℝ) : ℝ :=
  (∫ y in I ×ˢ univ, (V y.1 y.2)^p ∂(volume.prod ω)) ^ (1 / p)

/-- The analytic input from Lieberman, Theorem 7.36, after covering the sphere. -/
def LocalMaximum (P : Parameters) (s : ℝ) (A : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (V : ℝ → X → ℝ) : Prop :=
  (∀ t ∈ Ico s (s + P.ℓ), ∀ x, 0 ≤ V t x) →
  (∀ t ∈ Ioo s (s + P.ℓ), ∀ x, 0 ≤ L₀ A V t x) →
  ∀ t ∈ P.late s P.α, ∀ x, V t x ≤ P.C * lp ω P.p (P.late s P.β) V

/-- The analytic input from Lieberman, Theorem 7.37, with the time separation
between the earlier and later intervals made explicit. -/
def WeakHarnack (P : Parameters) (u : ℝ) (A : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (V : ℝ → X → ℝ) : Prop :=
  u + P.β * P.ℓ + 3 * P.R^2 ≤ u + (1 - P.η) * P.ℓ →
  (∀ t ∈ Ico u (u + P.ℓ), ∀ x, 0 ≤ V t x) →
  (∀ t ∈ Ioo u (u + P.ℓ), ∀ x, L₀ A V t x ≤ 0) →
  ∀ t ∈ P.late u P.η, ∀ x, lp ω P.p (Ico u (u + P.β * P.ℓ)) V ≤ P.D * V t x

variable [TopologicalSpace X]

/-- On one interval the function V represents the speed F in radial
coordinates. Equality of ranges at each time allows arbitrary changes of
parametrization. The estimates from Lieberman are assumed only for the two
exponential multiples of V to which they are applied. -/
structure Chart (P : Parameters) (F : ℝ → X → ℝ) (s : ℝ) where
  V : ℝ → X → ℝ
  A : ℝ → (X → ℝ) →ₗ[ℝ] (X → ℝ)
  values : ∀ t ∈ Ico s (s + 2 * P.ℓ), range (F t) = range (V t)
  cont : ContinuousOn (fun y : ℝ × X => V y.1 y.2) (Ico s (s + 2 * P.ℓ) ×ˢ univ)
  pos : ∀ t ∈ Ico s (s + 2 * P.ℓ), ∀ x, 0 < V t x
  upper : ∀ t ∈ Ico s (s + 2 * P.ℓ), ∀ x, V t x ≤ P.U
  diff : ∀ t ∈ Ioo s (s + 2 * P.ℓ), ∀ x, DifferentiableAt ℝ (fun r => V r x) t
  evolution : ∀ t ∈ Ioo s (s + 2 * P.ℓ), ∀ x, ∃ d₁ d₂ : ℝ,
    L₀ A V t x = -d₁ * V t x - d₂ ∧ 0 ≤ d₁ ∧
      d₁ ≤ P.K * (V t x)^2 ∧ |d₂| ≤ P.B * d₁
  maximum : LocalMaximum ω P s A (weighted (-P.γ) s V)
  harnack : WeakHarnack ω P (s + P.shift) A (weighted P.γ (s + P.shift) V)

variable {ω} {P : Parameters}

namespace Chart

variable (h : Chart ω P F s)
include h

theorem op_bound (ht : t ∈ Ioo s (s + 2 * P.ℓ)) (x : X) :
    |L₀ h.A h.V t x| ≤ P.γ * h.V t x := by
  obtain ⟨d₁, d₂, he, hd, hsq, hb⟩ := h.evolution t ht x
  rw [he]
  have ht' : t ∈ Ico s (s + 2 * P.ℓ) := ⟨ht.1.le, ht.2⟩
  exact operator_bound (h.pos t ht' x).le (h.upper t ht' x) P.square_nonneg
    P.anisotropy_nonneg hd hsq hb

theorem subsolution (ht : t ∈ Ioo s (s + 2 * P.ℓ)) (x : X) :
    0 ≤ L₀ h.A (weighted (-P.γ) s h.V) t x := by
  rw [L₀_weighted h.A _ _ (h.diff t ht x), neg_mul P.γ (h.V t x)]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (abs_le.mp (h.op_bound ht x)).1)

theorem supersolution (ht : t ∈ Ioo s (s + 2 * P.ℓ)) (x : X) :
    L₀ h.A (weighted P.γ (s + P.shift) h.V) t x ≤ 0 := by
  rw [L₀_weighted h.A _ _ (h.diff t ht x)]
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    (sub_nonpos.mpr (abs_le.mp (h.op_bound ht x)).2)

theorem weighted_integrable [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure ω] (a b : ℝ) :
    IntegrableOn (fun y : ℝ × X => (weighted a b h.V y.1 y.2)^P.p)
      (P.late s P.β ×ˢ univ) (volume.prod ω) := by
  let J := Icc (s + P.shift) (s + P.ℓ) ×ˢ (univ : Set X)
  have hc : ContinuousOn (fun y : ℝ × X => h.V y.1 y.2) J := by
    refine h.cont.mono fun y hy => ⟨⟨?_, ?_⟩, hy.2⟩
    · exact (le_add_of_nonneg_right P.shift_pos.le).trans hy.1.1
    · exact hy.1.2.trans_lt (by linarith [P.length_pos])
  have he : Continuous (fun y : ℝ × X => Real.exp (a * (y.1 - b))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_const))
  have hpow : ContinuousOn (fun y : ℝ × X => (weighted a b h.V y.1 y.2)^P.p) J :=
    (he.continuousOn.mul hc).rpow_const (fun _ _ => .inr P.exponent_pos.le)
  exact (hpow.integrableOn_compact (μ := volume.prod ω) (isCompact_Icc.prod isCompact_univ)).mono_set
    (fun _ hy => ⟨⟨hy.1.1, hy.1.2.le⟩, hy.2⟩)

theorem lp_le [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure ω] :
    lp ω P.p (P.late s P.β) (weighted (-P.γ) s h.V) ≤
      lp ω P.p (P.late s P.β) (weighted P.γ (s + P.shift) h.V) := by
  have ht (y : ℝ × X) (hy : y ∈ P.late s P.β ×ˢ univ) :
      s + P.shift ≤ y.1 ∧ y.1 ∈ Ico s (s + 2 * P.ℓ) :=
    ⟨hy.1.1, (le_add_of_nonneg_right P.shift_pos.le).trans hy.1.1,
      hy.1.2.trans (by linarith [P.length_pos])⟩
  unfold lp
  refine Real.rpow_le_rpow ?_ ?_ (one_div_pos.mpr P.exponent_pos).le
  · apply setIntegral_nonneg (measurableSet_Ico.prod MeasurableSet.univ)
    intro y hy
    exact Real.rpow_nonneg (mul_pos (Real.exp_pos _) (h.pos _ (ht y hy).2 y.2)).le _
  · refine setIntegral_mono_on (h.weighted_integrable _ _) (h.weighted_integrable _ _)
      (measurableSet_Ico.prod MeasurableSet.univ) fun y hy => ?_
    obtain ⟨hstart, hy'⟩ := ht y hy
    have hv := (h.pos _ hy' y.2).le
    refine Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le hv) ?_ P.exponent_pos.le
    apply mul_le_mul_of_nonneg_right _ hv
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr P.gamma_nonneg) (sub_nonneg.mpr hy'.1))).trans
      (Real.one_le_exp (mul_nonneg P.gamma_nonneg (sub_nonneg.mpr hstart)))

/-- Comparison in (6.5) on the first interval. -/
theorem maximum_estimate {r : ℝ} (hr : r ∈ P.late s P.α) (x : X) :
    F r x ≤ Real.exp (P.γ * P.ℓ) *
      (P.C * lp ω P.p (P.late s P.β) (weighted (-P.γ) s h.V)) := by
  have hsub : Ico s (s + P.ℓ) ⊆ Ico s (s + 2 * P.ℓ) :=
    fun _ ht => ⟨ht.1, ht.2.trans (by linarith [P.length_pos])⟩
  have hr' : r ∈ Ico s (s + 2 * P.ℓ) := hsub
    ⟨(le_add_of_nonneg_right (mul_pos (sub_pos.mpr (P.alpha_lt.trans P.beta_lt))
      P.length_pos).le).trans hr.1, hr.2⟩
  obtain ⟨y, hy⟩ := (show F r x ∈ range (h.V r) from
    (h.values r hr') ▸ mem_range_self x)
  have he := h.maximum
    (fun t ht z => (mul_pos (Real.exp_pos _) (h.pos _ (hsub ht) z)).le)
    (fun t ht z => h.subsolution ⟨ht.1, ht.2.trans (by linarith [P.length_pos])⟩ z) r hr y
  rw [← hy]
  calc
    _ ≤ Real.exp (P.γ * P.ℓ) * weighted (-P.γ) s h.V r y := by
      unfold weighted
      rw [← mul_assoc, ← Real.exp_add]
      apply le_mul_of_one_le_left (h.pos _ hr' y).le
      apply Real.one_le_exp
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
      exact mul_nonneg P.gamma_nonneg (by linarith [hr.2])
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

/-- Weak Harnack comparison on the shifted interval. -/
theorem harnack_estimate {r : ℝ} (hr : r ∈ P.late (s + P.shift) P.η) (y : X) :
    lp ω P.p (P.late s P.β) (weighted P.γ (s + P.shift) h.V) ≤
      P.D * (Real.exp (P.γ * P.ℓ) * F r y) := by
  have hsub : Ico (s + P.shift) (s + P.shift + P.ℓ) ⊆ Ico s (s + 2 * P.ℓ) :=
    fun _ ht => ⟨(le_add_of_nonneg_right P.shift_pos.le).trans ht.1,
      ht.2.trans (by linarith [P.shift_lt])⟩
  have hr' : r ∈ Ico s (s + 2 * P.ℓ) := hsub
    ⟨(le_add_of_nonneg_right (mul_pos (sub_pos.mpr P.eta_lt) P.length_pos).le).trans hr.1, hr.2⟩
  obtain ⟨z, hz⟩ := (show F r y ∈ range (h.V r) from (h.values r hr') ▸ mem_range_self y)
  have hw := h.harnack (by linarith [P.waiting])
    (fun t ht v => (mul_pos (Real.exp_pos _) (h.pos _ (hsub ht) v)).le)
    (fun t ht v => h.supersolution ⟨(lt_add_of_pos_right _ P.shift_pos).trans ht.1,
      ht.2.trans (by linarith [P.shift_lt])⟩ v) r hr z
  rw [P.overlap] at hw
  rw [← hz]
  refine hw.trans (mul_le_mul_of_nonneg_left ?_ P.harnack_pos.le)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hr.2]) P.gamma_nonneg))
    (h.pos _ hr' z).le

theorem comparison [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure ω] {r : ℝ}
    (hr : r ∈ P.late s P.α) (ht : t ∈ P.late (s + P.shift) P.η) (x y : X) :
    F r x ≤ P.factor * F t y := by
  have he := h.lp_le.trans (h.harnack_estimate ht y)
  refine (h.maximum_estimate hr x).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he P.maximum_pos.le)
    (Real.exp_pos _).le).trans_eq (by unfold Parameters.factor; ring)

end Chart

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure ω]

/-- Lemma 6.4 under the local analytic estimates. For early times we take
the minimum over a compact subset of the first chart. For every later time
we choose the chart in which the time is the left endpoint of the final
Harnack interval. -/
theorem uniform_lower {m : ℝ} (hm : 0 < m)
    (hpeak : ∀ t : ℝ, 0 ≤ t → ∃ x, m ≤ F t x)
    (hcharts : ∀ s : ℝ, 0 ≤ s → Nonempty (Chart ω P F s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, c ≤ F t x := by
  obtain ⟨h₀⟩ := hcharts 0 le_rfl
  have hearly : Icc 0 P.delay ⊆ Ico 0 (0 + 2 * P.ℓ) :=
    fun _ ht => ⟨ht.1, ht.2.trans_lt (by linarith [P.delay_lt])⟩
  have hsub : Icc 0 P.delay ×ˢ (univ : Set X) ⊆ Ico 0 (0 + 2 * P.ℓ) ×ˢ univ :=
    fun _ hy => ⟨hearly hy.1, hy.2⟩
  obtain ⟨a, ha, hmin⟩ := (isCompact_Icc.prod isCompact_univ).exists_forall_le'
    (h₀.cont.mono hsub) (fun y hy => h₀.pos _ (hearly hy.1) y.2)
  refine ⟨min a (m / P.factor), lt_min ha (div_pos hm P.factor_pos), ?_⟩
  intro t ht x
  rcases le_total t P.delay with he | hl
  · have hy : F t x ∈ range (h₀.V t) := (h₀.values t (hearly ⟨ht, he⟩)) ▸ mem_range_self x
    obtain ⟨y, hy'⟩ := hy
    exact (min_le_left _ _).trans ((hmin (t, y) ⟨⟨ht, he⟩, mem_univ _⟩).trans_eq hy')
  · let u := t - P.delay
    have hu : 0 ≤ u := sub_nonneg.mpr hl
    obtain ⟨h⟩ := hcharts u hu
    let r := u + (1 - P.α) * P.ℓ
    have hr : r ∈ P.late u P.α :=
      ⟨le_rfl, add_lt_add_right (by nlinarith [mul_pos P.alpha_pos P.length_pos]) _⟩
    have hr₀ : 0 ≤ r := add_nonneg hu (mul_pos
      (sub_pos.mpr (P.alpha_lt.trans P.beta_lt)) P.length_pos).le
    have ht' : t ∈ P.late (u + P.shift) P.η := by
      unfold Parameters.late
      have he : u + P.shift + (1 - P.η) * P.ℓ = t := by
        unfold u Parameters.delay
        ring
      exact ⟨he.le, by linarith [mul_pos P.eta_pos P.length_pos]⟩
    obtain ⟨y, hy⟩ := hpeak r hr₀
    exact (min_le_right _ _).trans ((div_le_iff₀' P.factor_pos).mpr
      (hy.trans (h.comparison hr ht' y x)))

/-- At contact with a circumscribed ball of radius R, the principal radii
are at most R. The binomial coefficient corresponds to unnormalized pₖ. -/
theorem uniform_lower_of_contact {n k : ℕ} {R : ℝ} (hkn : k ≤ n) (hR : 0 < R)
    (hcontact : ∀ t : ℝ, 0 ≤ t → ∃ x, ∃ r : Fin n → ℝ,
      (∀ i, 0 < r i ∧ r i ≤ R) ∧ F t x = (pk k r) ^ (-(1 : ℝ) / k))
    (hcharts : ∀ s : ℝ, 0 ≤ s → Nonempty (Chart ω P F s)) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ x, c ≤ F t x := by
  have hb : 0 < (n.choose k : ℝ) * R^k :=
    mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) (pow_pos hR _)
  refine uniform_lower (Real.rpow_pos_of_pos hb (-(1 : ℝ) / k)) ?_ hcharts
  intro t ht
  obtain ⟨x, r, hr, he⟩ := hcontact t ht
  refine ⟨x, ?_⟩
  rw [he, ← pk_const]
  exact Real.rpow_le_rpow_of_nonpos (pk_pos hkn (fun i => (hr i).1))
    (pk_mono k (fun i => (hr i).1.le) (fun i => (hr i).2))
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))

omit [T2Space X] [CompactSpace X] [SecondCountableTopology X]
    [OpensMeasurableSpace X] [IsFiniteMeasure ω] in
/-- The compact subset of the positive cone in the last assertion of Lemma 6.4. -/
theorem compact_curvatures {n k : ℕ} {κ : ℝ → X → Fin n → ℝ} {ε m : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hε : 0 < ε) (hm : 0 < m)
    (hκ : ∀ t : ℝ, 0 ≤ t → ∀ x i, 0 < κ t x i)
    (hpin : ∀ t : ℝ, 0 ≤ t → ∀ x i, ε * (∑ j, κ t x j) ≤ κ t x i)
    (hspeed : ∀ t : ℝ, 0 ≤ t → ∀ x, F t x = curvatureSpeed k (κ t x))
    (hlower : ∀ t : ℝ, 0 ≤ t → ∀ x, m ≤ F t x)
    (hcharts : ∀ s : ℝ, 0 ≤ s → Nonempty (Chart ω P F s)) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x, κ t x ∈ K := by
  let C := (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹
  have hbin : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hc : 0 < C := inv_pos.mpr (mul_pos hε (Real.rpow_pos_of_pos hbin _))
  refine ⟨Icc (fun _ => ε * m) (fun _ => C * P.U), isCompact_Icc,
    fun v hv i => (mul_pos hε hm).trans_le (hv.1 i), ?_⟩
  intro t ht x
  obtain ⟨h⟩ := hcharts t ht
  have htt : t ∈ Ico t (t + 2 * P.ℓ) :=
    ⟨le_rfl, lt_add_of_pos_right _ (mul_pos zero_lt_two P.length_pos)⟩
  have hy : F t x ∈ range (h.V t) := (h.values t htt) ▸ mem_range_self x
  obtain ⟨y, hy'⟩ := hy
  have hub : F t x ≤ P.U := hy' ▸ h.upper _ htt y
  have hcomp := curvatureSpeed_comparison hk hkn (hκ t ht x) hε (hpin t ht x)
  rw [← hspeed t ht x] at hcomp
  exact ⟨fun i => (mul_le_mul_of_nonneg_left (hlower t ht x) hε.le).trans (hcomp i).1,
    fun i => (hcomp i).2.trans (mul_le_mul_of_nonneg_left hub hc.le)⟩

section Sphere

open Spherical

variable {n k : ℕ} {R ε : ℝ} {S : ℝ → Directions n → ℝ}
    {r : ℝ → Directions n → Fin n → ℝ}

/-- The radius comparison with a ball at a maximum of the support function. -/
theorem contact_radii {s : Directions n → ℝ} {v : Directions n → Fin n → ℝ}
    (hR : 0 < R) (hs : Continuous s) (hupper : ∀ u, s u ≤ R)
    (hr : ∀ u, PrincipalRadii s u (v u)) :
    ∃ u, ∀ i, 0 < v u i ∧ v u i ≤ R := by
  have := directions_nonempty n
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hs.continuousOn
  have hcmp := (hr u).compare (principal_constant u hR)
    (fun w => sub_le_sub (hu (mem_univ w)) le_rfl)
  refine ⟨u, fun i => ⟨(hr u).1 i, ?_⟩⟩
  obtain ⟨j, rfl⟩ := (Tuple.sort (v u)).surjective i
  exact (hcmp j).trans (by linarith [hupper u])

/-- Lemma 6.4 for positive principal radii in normal coordinates. Each chart
may represent the same hypersurfaces in different radial coordinates. -/
theorem lemma_6_4 {F : ℝ → Directions n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hR : 0 < R) (hε : 0 < ε)
    (hs : ∀ t : ℝ, 0 ≤ t → Continuous (S t))
    (hupper : ∀ t : ℝ, 0 ≤ t → ∀ u, S t u ≤ R)
    (hr : ∀ t : ℝ, 0 ≤ t → ∀ u, PrincipalRadii (S t) u (r t u))
    (hpin : ∀ t : ℝ, 0 ≤ t → ∀ u i, ε * (∑ j, (r t u j)⁻¹) ≤ (r t u i)⁻¹)
    (hspeed : ∀ t : ℝ, 0 ≤ t → ∀ u, F t u = (pk k (r t u)) ^ (-(1 : ℝ) / k))
    (hcharts : ∀ s : ℝ, 0 ≤ s → Nonempty (Chart (area n) P F s)) :
    (∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 ≤ t → ∀ u, c ≤ F t u) ∧
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ u, (fun i => (r t u i)⁻¹) ∈ K := by
  have hcontact (t : ℝ) (ht : 0 ≤ t) :
      ∃ u, ∃ v : Fin n → ℝ, (∀ i, 0 < v i ∧ v i ≤ R) ∧ F t u = (pk k v) ^ (-(1 : ℝ) / k) := by
    obtain ⟨u, hu⟩ := contact_radii hR (hs t ht) (hupper t ht) (hr t ht)
    exact ⟨u, r t u, hu, hspeed t ht u⟩
  obtain ⟨m, hm, hl⟩ := uniform_lower_of_contact hkn hR hcontact hcharts
  have hκ (t : ℝ) (ht : 0 ≤ t) (u : Directions n) (i : Fin n) : 0 < (r t u i)⁻¹ :=
    inv_pos.mpr ((hr t ht u).1 i)
  refine ⟨⟨m, hm, hl⟩, compact_curvatures (κ := fun t u i => (r t u i)⁻¹)
    hk hkn hε hm hκ hpin ?_ hl hcharts⟩
  intro t ht u
  rw [curvatureSpeed_eq hkn (hκ t ht u), hspeed t ht u]
  simp only [inv_inv]

end Sphere

end ChristoffelMinkowski.LowerSpeed
