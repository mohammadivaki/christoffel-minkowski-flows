module

public import ChristoffelMinkowski.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound for the speed on finite intervals

At a spatial maximum of the reciprocal speed, the drift in (2.1) vanishes.
The upper bound on the spherical Hessian of f plus f times the metric then
controls the reaction term by a multiple of the contraction of the
linearization of F with the square of the shape operator. Pinching removes
the factor F⁻², as in Lemma 5.3.
-/

@[expose] public section
noncomputable section

namespace ChristoffelMinkowski.Curvature

open Set Filter Topology Pinching Evolution

variable {n k : ℕ} {A : Frame n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {M H ε t : ℝ} {dt B b : Fin n → Fin n → ℝ}

/-- The diagonal second derivative of the reciprocal along a principal curve
at a spatial minimum of the speed. -/
theorem reciprocal_test {U dU : ℝ → ℝ} {a : ℝ}
    (hu : 0 < U 0) (hm : ∀ r, U 0 ≤ U r)
    (hd : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt U (dU r) r) (hdd : HasDerivAt dU a 0) :
    dU 0 = 0 ∧ 0 ≤ a ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => 1 / U s) (-dU r / (U r)^2) r) ∧
    HasDerivAt (fun r => -dU r / (U r)^2) (-a / (U 0)^2) 0 := by
  have hmin : IsLocalMin U 0 := Eventually.of_forall hm
  have hz := hmin.hasDerivAt_eq_zero hd.self_of_nhds
  refine ⟨hz, WeakLimit.second_nonneg hm hd hdd, ?_, ?_⟩
  · filter_upwards [hd] with r hr
    simpa only [one_div] using! hr.inv (hu.trans_le (hm r)).ne'
  apply (hdd.neg.div (hd.self_of_nhds.pow 2) (pow_ne_zero 2 hu.ne')).congr_deriv
  simp only [Pi.pow_apply, Pi.neg_apply, hz, neg_zero, zero_mul, sub_zero, sq]
  rw [mul_div_mul_right _ _ (mul_ne_zero hu.ne' hu.ne')]

/-- At the critical point the reciprocal Hessian is −B/F².
The first inequality is the spatial maximum principle. -/
theorem reciprocal_operator {dF : ℝ} (hell : ∀ i, 0 ≤ A.dF i) (hmin : ∀ i, 0 ≤ B i i) :
    -dF / A.F^2 ≤ L A (-dF / A.F^2) (fun i j => -(B i j) / A.F^2) ∧
    L A (-dF / A.F^2) (fun i j => -(B i j) / A.F^2) = -(L A dF B) / A.F^2 := by
  unfold L
  constructor
  · exact le_sub_iff_add_le.mpr <| add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hell i)
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hmin i)) (sq_nonneg _)))
  · simp only [← mul_div_assoc, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_div]
    ring

theorem anisotropy_upper (hell : ∀ i, 0 ≤ A.dF i) (ha : ∀ i, A.f + A.q i ≤ H) :
    traceSquare A * A.f + (∑ i, A.dF i * A.q i * (A.κ i)^2) ≤ H * traceSquare A := by
  rw [traceSquare, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := mul_le_mul_of_nonneg_right (ha i) (mul_nonneg (hell i) (sq_nonneg (A.κ i)))
  linarith only [hi]

/-- Equation (2.1) at a spatial minimum of F, before applying the pinching estimate. -/
theorem reciprocal_evolution_bound (N : Normal A V) (C : Covariant A)
    (hell : ∀ i, 0 ≤ A.dF i) (hF : 0 < A.F)
    (hμ : 0 ≤ A.μ) (hM : A.μ ≤ M) (hH : 0 ≤ H) (ha : ∀ i, A.f + A.q i ≤ H)
    (hv : Variation A dt B b) (hb : N.HessianRule b)
    (hgrad : ∀ i, gradF A i = 0) (hmin : ∀ i, 0 ≤ B i i) :
    let d := -(∑ i, A.dF i * dt i i) / A.F^2
    d ≤ L A d (fun i j => -(B i j) / A.F^2) ∧
      L A d (fun i j => -(B i j) / A.F^2) ≤ M * H / A.F^2 * traceSquare A := by
  intro d
  have hD : 0 ≤ traceSquare A :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hell i) (sq_nonneg _)
  have he := N.curvature C hv hb rfl
  simp only [hgrad, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero] at he
  have h := reciprocal_operator (dF := ∑ i, A.dF i * dt i i) (B := B) hell hmin
  refine ⟨h.1, h.2.trans_le ?_⟩
  rw [he, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hu := (mul_le_mul_of_nonneg_left (anisotropy_upper hell ha) hμ).trans
    (mul_le_mul_of_nonneg_right hM (mul_nonneg hH hD))
  linarith only [hu, mul_nonneg hD hF.le]

/-- The derivative bound used in the affine comparison for 1/F. -/
theorem reciprocal_from_evolution {F : ℝ → ℝ} (N : Normal A V) (C : Covariant A)
    (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < A.κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, A.κ j) ≤ A.κ i)
    (hF : A.F = curvatureSpeed k A.κ)
    (hd : ∀ i, A.dF i = fderiv ℝ (curvatureSpeed k) A.κ (Pi.single i 1))
    (hμ : 0 ≤ A.μ) (hM : A.μ ≤ M) (hH : 0 ≤ H) (ha : ∀ i, A.f + A.q i ≤ H)
    (hv : Variation A dt B b) (hb : N.HessianRule b)
    (hFt : HasDerivAt F (∑ i, A.dF i * dt i i) t) (hval : F t = A.F)
    (hgrad : ∀ i, gradF A i = 0) (hmin : ∀ i, 0 ≤ B i i) :
    ∃ d, HasDerivAt (fun r => 1 / F r) d t ∧
      d ≤ M * H * (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ := by
  have hpos : 0 < A.F := hF.symm ▸ curvatureSpeed_pos k hκ
  have h := reciprocal_evolution_bound N C (elliptic_diagonal hkn hκ hd)
    hpos hμ hM hH ha hv hb hgrad hmin
  refine ⟨-(∑ i, A.dF i * dt i i) / A.F^2, ?_, ?_⟩
  · simpa only [one_div, hval] using! hFt.inv (hval.symm ▸ hpos.ne')
  · apply reciprocal_rate_of_pinching hk hkn hκ hε hpin (mul_nonneg (hμ.trans hM) hH)
    rw [← hF, ← traceSquare_eq hd]
    exact h.1.trans h.2

variable {X : Type*} {F : ℝ → X → ℝ} {x : X}

/-- Pointwise geometric data in principal coordinates. The curves in the
parameter manifold realize the covariant first and second derivatives of F
in the principal directions. -/
structure ReciprocalData (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (n k : ℕ) (ε M H : ℝ) (F : ℝ → X → ℝ) (t : ℝ) (x : X) where
  A : Frame n
  N : Normal A V
  C : Covariant A
  dt : Fin n → Fin n → ℝ
  B : Fin n → Fin n → ℝ
  b : Fin n → Fin n → ℝ
  positive : ∀ i, 0 < A.κ i
  pinching : ∀ i, ε * (∑ j, A.κ j) ≤ A.κ i
  speed : A.F = curvatureSpeed k A.κ
  linearization : ∀ i, A.dF i = fderiv ℝ (curvatureSpeed k) A.κ (Pi.single i 1)
  multiplier_nonneg : 0 ≤ A.μ
  multiplier_bound : A.μ ≤ M
  anisotropy : ∀ i, A.f + A.q i ≤ H
  variation : Variation A dt B b
  hessian : N.HessianRule b
  time : HasDerivAt (fun r => F r x) (∑ i, A.dF i * dt i i) t
  value : F t x = A.F
  directions : ∀ i, ∃ (c : ℝ → X) (d : ℝ → ℝ), c 0 = x ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => F t (c s)) (d r) r) ∧
    d 0 = gradF A i ∧ HasDerivAt d (B i i) 0

theorem ReciprocalData.maximum (D : ReciprocalData V n k ε M H F t x)
    (hk : 0 < k) (hkn : k ≤ n) (hε : 0 < ε) (hH : 0 ≤ H)
    (hpos : ∀ y, 0 < F t y) (hx : IsMaxOn (fun y => 1 / F t y) univ x) :
    ∃ d, HasDerivAt (fun r => 1 / F r x) d t ∧
      d ≤ M * H * (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ := by
  have hmin (y : X) : F t x ≤ F t y := by
    have hu : 1 / F t y ≤ 1 / F t x := hx (mem_univ y)
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (one_div_pos.mpr (hpos y)) hu
  have htest (i : Fin n) : gradF D.A i = 0 ∧ 0 ≤ D.B i i := by
    obtain ⟨c, d, hc, hd, he, hdd⟩ := D.directions i
    have h := reciprocal_test (U := fun s => F t (c s)) (hpos (c 0))
      (fun r => by rw [hc]; exact hmin (c r)) hd hdd
    exact ⟨he.symm.trans h.1, h.2.1⟩
  exact reciprocal_from_evolution D.N D.C hk hkn D.positive hε D.pinching D.speed
    D.linearization D.multiplier_nonneg D.multiplier_bound hH D.anisotropy
    D.variation D.hessian D.time D.value (fun i => (htest i).1) (fun i => (htest i).2)

variable [TopologicalSpace X] [CompactSpace X] {T B₀ : ℝ}

/-- Lemma 5.3 with explicit dependence on the initial reciprocal bound
and the length of the time interval. -/
theorem lemma_5_3 (hk : 0 < k) (hkn : k ≤ n) (hε : 0 < ε) (hH : 0 ≤ H)
    (hpos : ∀ t ∈ Icc 0 T, ∀ x, 0 < F t x)
    (hc : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (h₀ : ∀ x, 1 / F 0 x ≤ B₀)
    (hdata : ∀ t ∈ Ioc 0 T, ∀ x, IsMaxOn (fun y => 1 / F t y) univ x →
      Nonempty (ReciprocalData V n k ε M H F t x)) :
    ∀ t ∈ Icc 0 T, ∀ x,
      1 / (B₀ + M * H * (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * t) ≤ F t x := by
  intro t ht x
  have hsub : Icc (0 : ℝ) t ×ˢ (univ : Set X) ⊆ Icc (0 : ℝ) T ×ˢ univ :=
    prod_mono (Icc_subset_Icc_right ht.2) Subset.rfl
  refine speed_lower ht.1 (hpos t ht) (continuousOn_const.div (hc.mono hsub)
    (fun p hp => (hpos p.1 (hsub hp).1 p.2).ne')) h₀ ?_ x
  intro r hr y hy
  have hr' : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
  obtain ⟨D⟩ := hdata r hr' y hy
  exact D.maximum hk hkn hε hH (hpos r ⟨hr'.1.le, hr'.2⟩) hy

/-- The lower bound persists up to a finite maximal time T, without any
continuity assumption at T. Together with Lemma 5.2 and pinching this
confines the principal curvatures to a compact subset of the positive cone. -/
theorem finite_time_curvatures [Nonempty X] {U : ℝ} {κ : ℝ → X → Fin n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hε : 0 < ε) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hT : 0 < T) (hc : ContinuousOn (fun p : ℝ × X => F p.1 p.2) (Ico 0 T ×ˢ univ))
    (hupper : ∀ t ∈ Ico 0 T, ∀ x, F t x ≤ U)
    (hκ : ∀ t ∈ Ico 0 T, ∀ x i, 0 < κ t x i)
    (hpin : ∀ t ∈ Ico 0 T, ∀ x i, ε * (∑ j, κ t x j) ≤ κ t x i)
    (hs : ∀ t ∈ Ico 0 T, ∀ x, F t x = curvatureSpeed k (κ t x))
    (hdata : ∀ t ∈ Ioo 0 T, ∀ x, IsMaxOn (fun y => 1 / F t y) univ x →
      Nonempty (ReciprocalData V n k ε M H F t x)) :
    ∃ c : ℝ, 0 < c ∧ (∀ t ∈ Ico 0 T, ∀ x, c ≤ F t x) ∧
      ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧
        ∀ t ∈ Ico 0 T, ∀ x, κ t x ∈ K := by
  have hpos (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) : 0 < F t x :=
    (curvatureSpeed_pos k (hκ t ht x)).trans_eq (hs t ht x).symm
  have h₀ : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hinit : ContinuousOn (fun x => F 0 x) univ :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨h₀, mem_univ x⟩)
  have hrec : ContinuousOn (fun x => 1 / F 0 x) univ :=
    continuousOn_const.div hinit (fun x _ => (hpos 0 h₀ x).ne')
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hrec
  let D := (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹
  have hD : 0 < D := inv_pos.mpr (mul_pos hε
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) _))
  have hC : 0 ≤ M * H * D := mul_nonneg (mul_nonneg hM hH) hD.le
  let c := 1 / (1 / F 0 y + M * H * D * T)
  have hc' : 0 < c := one_div_pos.mpr (add_pos_of_pos_of_nonneg
    (one_div_pos.mpr (hpos 0 h₀ y)) (mul_nonneg hC hT.le))
  have hl (t : ℝ) (ht : t ∈ Ico 0 T) (x : X) : c ≤ F t x := by
    have hsub : Icc (0 : ℝ) t ⊆ Ico 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt ht.2⟩
    refine (one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg
      (one_div_pos.mpr (hpos 0 h₀ y)) (mul_nonneg hC ht.1))
        (add_le_add_right (mul_le_mul_of_nonneg_left ht.2.le hC) _)).trans ?_
    exact lemma_5_3 hk hkn hε hH (fun r hr => hpos r (hsub hr))
      (hc.mono (prod_mono hsub Subset.rfl)) (fun z => hy (mem_univ z))
      (fun r hr => hdata r ⟨hr.1, hr.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩ x
  refine ⟨c, hc', hl, Icc (fun _ => ε * c) (fun _ => D * U), isCompact_Icc,
    fun v hv i => (mul_pos hε hc').trans_le (hv.1 i), ?_⟩
  intro t ht x
  have h := curvatureSpeed_comparison hk hkn (hκ t ht x) hε (hpin t ht x)
  rw [← hs t ht x] at h
  exact ⟨fun i => (mul_le_mul_of_nonneg_left (hl t ht x) hε.le).trans (h i).1,
    fun i => (h i).2.trans (mul_le_mul_of_nonneg_left (hupper t ht x) hD.le)⟩

end ChristoffelMinkowski.Curvature
