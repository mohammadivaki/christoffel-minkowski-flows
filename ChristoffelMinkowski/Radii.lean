module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Principal radii and the speed in (1.8)

We take the elementary symmetric polynomial without dividing by the binomial coefficient,
as in Bryan, Ivaki and Scheuer, *Christoffel-Minkowski flows*. Its arguments are the
principal radii in (1.1) and the principal curvatures in the quotient in (1.8).
-/

public section

open Finset

namespace ChristoffelMinkowski

noncomputable section

variable {n k : ℕ} {r : Fin n → ℝ}

/-- The elementary symmetric polynomial of degree `k` in `n` variables. -/
@[expose] def pk (k : ℕ) (r : Fin n → ℝ) : ℝ :=
  ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, r i

@[simp] theorem pk_zero (r : Fin n → ℝ) : pk 0 r = 1 := by
  simp [pk]

theorem pk_one (r : Fin n → ℝ) : pk 1 r = ∑ i, r i := by
  simp [pk, powersetCard_one]

theorem pk_top (r : Fin n → ℝ) : pk n r = ∏ i, r i := by
  have h : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using powersetCard_self (univ : Finset (Fin n))
  simp [pk, h]

theorem pk_perm (k : ℕ) (r : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    pk k (fun i => r (e i)) = pk k r := by
  unfold pk
  conv_rhs => rw [← map_univ_equiv e, powersetCard_map, sum_map]
  exact sum_congr rfl fun s _ => (prod_map s e.toEmbedding r).symm

theorem pk_pos (hkn : k ≤ n) (hr : ∀ i, 0 < r i) : 0 < pk k r := by
  apply sum_pos (fun _ _ => prod_pos (fun i _ => hr i))
  simpa using hkn

theorem pk_mono (k : ℕ) {q : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hrq : ∀ i, r i ≤ q i) : pk k r ≤ pk k q :=
  sum_le_sum fun _ _ => prod_le_prod₀ (fun i _ => hr i) (fun i _ => hrq i)

theorem continuous_pk (k : ℕ) : Continuous (pk (n := n) k) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetProd _ fun i _ => continuous_apply i

theorem pk_scale (k : ℕ) (a : ℝ) (r : Fin n → ℝ) :
    pk k (fun i => a * r i) = a ^ k * pk k r := by
  unfold pk
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hs).2]

/-- On a round sphere of radius `a`, every principal radius equals `a`. -/
theorem pk_const (n k : ℕ) (a : ℝ) :
    pk k (fun _ : Fin n => a) = (n.choose k : ℝ) * a ^ k := by
  have h : pk k (fun _ : Fin n => (1 : ℝ)) = (n.choose k : ℝ) := by
    simp [pk]
  simpa [h, mul_comm] using pk_scale k a (fun _ : Fin n => (1 : ℝ))

/-- Among round spheres, a positive constant prescription determines the radius uniquely. -/
theorem existsUnique_radius {φ : ℝ} (hk : 0 < k) (hkn : k ≤ n) (hφ : 0 < φ) :
    ∃! a : ℝ, 0 < a ∧ pk k (fun _ : Fin n => a) = φ := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hq := div_pos hφ hc
  refine ⟨(φ / (n.choose k : ℝ)) ^ (k : ℝ)⁻¹, ⟨Real.rpow_pos_of_pos hq _, ?_⟩, ?_⟩
  · rw [pk_const, Real.rpow_inv_natCast_pow hq.le hk.ne', mul_div_cancel₀ _ hc.ne']
  · rintro a ⟨ha, he⟩
    rw [pk_const] at he
    rw [← he, mul_div_cancel_left₀ _ hc.ne', Real.pow_rpow_inv_natCast ha.le hk.ne']

/-- Complementing the index set of each monomial interchanges degrees `k` and `n-k`. -/
theorem pk_inv_mul_top_ne (hkn : k ≤ n) (hr : ∀ i, r i ≠ 0) :
    pk k (fun i => (r i)⁻¹) * pk n r = pk (n - k) r := by
  rw [pk_top]
  unfold pk
  rw [sum_mul]
  refine sum_bij' (fun s _ => sᶜ) (fun s _ => sᶜ) ?_ ?_ (fun _ _ => compl_compl _)
    (fun _ _ => compl_compl _) ?_
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hs).2]⟩
  · intro s hs
    exact mem_powersetCard.mpr ⟨subset_univ _,
      by rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp hs).2, Nat.sub_sub_self hkn]⟩
  · intro s _
    have hp : (∏ i ∈ s, r i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hr i
    rw [prod_inv_distrib, ← prod_mul_prod_compl s r, inv_mul_cancel_left₀ hp]

theorem pk_inv_mul_top (hkn : k ≤ n) (hr : ∀ i, 0 < r i) :
    pk k (fun i => (r i)⁻¹) * pk n r = pk (n - k) r :=
  pk_inv_mul_top_ne hkn (fun i => (hr i).ne')

/-- The curvature quotient in (1.8), evaluated at the principal curvatures. -/
@[expose] def curvatureSpeed (k : ℕ) (κ : Fin n → ℝ) : ℝ :=
  (pk n κ / pk (n - k) κ) ^ ((1 : ℝ) / k)

/-- The local terms in (1.4) and (1.8) agree when the radii are reciprocal curvatures. -/
theorem curvatureSpeed_eq (hkn : k ≤ n) (hr : ∀ i, 0 < r i) :
    curvatureSpeed k r = (pk k (fun i => (r i)⁻¹)) ^ (-(1 : ℝ) / k) := by
  have h : pk k (fun i => (r i)⁻¹) = pk (n - k) r / pk n r :=
    (eq_div_iff (pk_pos le_rfl hr).ne').mpr (pk_inv_mul_top hkn hr)
  have hp := pk_pos hkn (fun i => inv_pos.mpr (hr i))
  unfold curvatureSpeed
  rw [neg_div, Real.rpow_neg hp.le, ← Real.inv_rpow hp.le, h, inv_div]

/-- The change of scale from (6.6) to (1.1). -/
theorem pk_rescale {γ φ : ℝ} (hk : 0 < k) (hγ : 0 < γ) (h : pk k r = γ * φ) :
    pk k (fun i => γ ^ (-(1 : ℝ) / k) * r i) = φ := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [pk_scale, ← Real.rpow_mul_natCast hγ.le, div_mul_cancel₀ _ hk',
    Real.rpow_neg_one, h, inv_mul_cancel_left₀ hγ.ne']

section Pinching

variable {ε : ℝ}

/-- The principal curvature inequality in Proposition 3.1 bounds every ratio of radii. -/
theorem radii_pinching (hr : ∀ i, 0 < r i) (hε : 0 < ε)
    (hpin : ∀ i, ε * (∑ j, (r j)⁻¹) ≤ (r i)⁻¹) (i j : Fin n) :
    ε * r i ≤ r j := by
  have h : (r j)⁻¹ ≤ ∑ l, (r l)⁻¹ :=
    single_le_sum (fun l _ => (inv_pos.mpr (hr l)).le) (mem_univ j)
  have h' := (mul_le_mul_of_nonneg_left h hε.le).trans (hpin i)
  rw [mul_inv_le_iff₀ (hr j), le_inv_mul_iff₀ (hr i), mul_comm] at h'
  exact h'

theorem radius_le_pk_root (hk : 0 < k) (hkn : k ≤ n) (hr : ∀ i, 0 < r i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, (r j)⁻¹) ≤ (r i)⁻¹) (i : Fin n) :
    ε * r i ≤ (pk k r) ^ (k : ℝ)⁻¹ := by
  have hnonneg := (mul_pos hε (hr i)).le
  have hc : 1 ≤ (n.choose k : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.choose_pos hkn)
  have h : (ε * r i) ^ k ≤ pk k r := calc
    _ ≤ (n.choose k : ℝ) * (ε * r i) ^ k :=
      le_mul_of_one_le_left (pow_nonneg hnonneg _) hc
    _ = pk k (fun _ : Fin n => ε * r i) := (pk_const n k _).symm
    _ ≤ _ := pk_mono k (fun _ => hnonneg) (radii_pinching hr hε hpin i)
  have hroot := Real.rpow_le_rpow (pow_nonneg hnonneg k) h (inv_nonneg.mpr (Nat.cast_nonneg k))
  rwa [Real.pow_rpow_inv_natCast hnonneg hk.ne'] at hroot

/-- The pointwise lower bound for the numerator of the global term in Lemma 4.3. -/
theorem pk_prev_le_of_pinching (hk : 0 < k) (hkn : k ≤ n) (hr : ∀ i, 0 < r i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, (r j)⁻¹) ≤ (r i)⁻¹) :
    (ε ^ (k - 1) / (n.choose (k - 1) : ℝ)) * pk (k - 1) r ≤
      (pk k r) ^ (((k : ℝ) - 1) / k) := by
  have hc : 0 < (n.choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans hkn))
  have h := pk_mono (k - 1) (fun i => (mul_pos hε (hr i)).le)
    (radius_le_pk_root hk hkn hr hε hpin)
  rw [pk_scale, pk_const, ← Real.rpow_mul_natCast (pk_pos hkn hr).le,
    Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one, inv_mul_eq_div] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ (n.choose (k - 1) : ℝ)]
  exact h

end Pinching

section Differential

open Filter Topology
open scoped ContDiff

variable {κ : Fin n → ℝ} {ε : ℝ}

theorem contDiff_pk (k : ℕ) : ContDiff ℝ ∞ (pk (n := n) k) := by
  have hd (s : Finset (Fin n)) :
      ContDiff ℝ ∞ (fun x : Fin n → ℝ => ∏ i ∈ s, x i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert i s h ih =>
      simp only [prod_insert h]
      exact (contDiff_apply ℝ (fun _ => ℝ) i).mul ih
  unfold pk
  exact ContDiff.sum fun s _ => hd s

theorem differentiable_pk (k : ℕ) : Differentiable ℝ (pk (n := n) k) :=
  (contDiff_pk k).differentiable (by simp)

theorem curvatureSpeed_pos (k : ℕ) (hκ : ∀ i, 0 < κ i) : 0 < curvatureSpeed k κ :=
  Real.rpow_pos_of_pos (div_pos (pk_pos le_rfl hκ) (pk_pos (Nat.sub_le n k) hκ)) _

theorem contDiffAt_curvatureSpeed (k : ℕ) (hκ : ∀ i, 0 < κ i) :
    ContDiffAt ℝ ∞ (curvatureSpeed k) κ := by
  have hd := pk_pos (Nat.sub_le n k) hκ
  have h : ContDiffAt ℝ ∞ (fun x => pk n x / pk (n - k) x) κ :=
    (contDiff_pk n).contDiffAt.div (contDiff_pk (n - k)).contDiffAt hd.ne'
  exact h.rpow_const_of_ne (div_pos (pk_pos le_rfl hκ) hd).ne'

theorem differentiableAt_curvatureSpeed (k : ℕ) (hκ : ∀ i, 0 < κ i) :
    DifferentiableAt ℝ (curvatureSpeed k) κ :=
  (contDiffAt_curvatureSpeed k hκ).differentiableAt (by simp)

theorem curvatureSpeed_mono (hkn : k ≤ n) {η : Fin n → ℝ}
    (hκ : ∀ i, 0 < κ i) (h : κ ≤ η) : curvatureSpeed k κ ≤ curvatureSpeed k η := by
  have hη (i) := (hκ i).trans_le (h i)
  rw [curvatureSpeed_eq hkn hκ, curvatureSpeed_eq hkn hη]
  refine Real.rpow_le_rpow_of_nonpos (pk_pos hkn (fun i => inv_pos.mpr (hη i)))
    (pk_mono k (fun i => (inv_pos.mpr (hη i)).le) ?_) ?_
  · exact fun i => (inv_le_inv₀ (hη i) (hκ i)).mpr (h i)
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) (Nat.cast_nonneg _)

theorem curvatureSpeed_scale (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    {a : ℝ} (ha : 0 < a) : curvatureSpeed k (a • κ) = a * curvatureSpeed k κ := by
  have h : a ^ n = a ^ (n - k) * a ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
  have hq := div_pos (pk_pos le_rfl hκ) (pk_pos (Nat.sub_le n k) hκ)
  unfold curvatureSpeed
  change (pk n (fun i => a * κ i) / pk (n - k) (fun i => a * κ i)) ^ _ = _
  rw [pk_scale, pk_scale, mul_div_mul_comm, h, mul_div_cancel_left₀ _ (pow_pos ha _).ne',
    Real.mul_rpow (pow_nonneg ha.le _) hq.le, one_div, Real.pow_rpow_inv_natCast ha.le hk.ne']

theorem curvatureSpeed_euler (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i) :
    fderiv ℝ (curvatureSpeed k) κ κ = curvatureSpeed k κ := by
  have hd := (differentiableAt_curvatureSpeed k hκ).hasFDerivAt
  have h := hd.apply_self_eq_smul_of_eventuallyEq (hasDerivAt_id' (1 : ℝ)) (by
    filter_upwards [lt_mem_nhds zero_lt_one] with a ha
    exact curvatureSpeed_scale hk hkn hκ ha)
  simpa only [one_smul] using h

/-- On the positive cone the differential is nonnegative on nonnegative directions. -/
theorem monotone_fderiv_curvatureSpeed (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i) :
    Monotone (fderiv ℝ (curvatureSpeed k) κ) := by
  intro u v huv
  rw [← sub_nonneg, ← map_sub]
  have hd := (differentiableAt_curvatureSpeed k hκ).hasFDerivAt.hasLineDerivAt (v - u)
  unfold HasLineDerivAt at hd
  refine hd.hasDerivWithinAt.nonneg_of_monotoneOn (uniqueDiffWithinAt_Ici _).accPt ?_
  intro s hs t _ hst
  refine curvatureSpeed_mono hkn (fun i => ?_) (fun i => ?_)
  · exact add_pos_of_pos_of_nonneg (hκ i) (mul_nonneg hs (sub_nonneg.mpr (huv i)))
  · exact add_le_add_right (mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr (huv i))) _

theorem curvatureSpeed_one (hkn : k ≤ n) :
    curvatureSpeed k (1 : Fin n → ℝ) = (n.choose k : ℝ) ^ (-(1 : ℝ) / k) := by
  rw [curvatureSpeed_eq (r := 1) hkn (fun _ => zero_lt_one)]
  simp [pk_const]

/-- Comparison of every principal curvature with F under the pinching in Proposition 3.1. -/
theorem curvatureSpeed_comparison (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i) (i : Fin n) :
    ε * curvatureSpeed k κ ≤ κ i ∧
    κ i ≤ (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * curvatureSpeed k κ := by
  have h (u v : Fin n) : ε * κ u ≤ κ v :=
    (mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (hκ j).le) (mem_univ u))
      hε.le).trans (hpin v)
  have hc : 1 ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.one_le_of_lt (Nat.choose_pos hkn)
  have h₁ (j : Fin n) : 0 < (1 : Fin n → ℝ) j := zero_lt_one
  constructor
  · have hle : ε • κ ≤ κ i • (1 : Fin n → ℝ) := fun j => by
      simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using h j i
    have H := curvatureSpeed_mono (κ := ε • κ) hkn (fun j => mul_pos hε (hκ j)) hle
    rw [curvatureSpeed_scale hk hkn hκ hε, curvatureSpeed_scale hk hkn h₁ (hκ i),
      curvatureSpeed_one hkn] at H
    exact H.trans (mul_le_of_le_one_right (hκ i).le
      (Real.rpow_le_one_of_one_le_of_nonpos hc
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr zero_le_one) (Nat.cast_nonneg _))))
  · have hle : (ε * κ i) • (1 : Fin n → ℝ) ≤ κ := fun j => by
      simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using h i j
    have H := curvatureSpeed_mono (κ := (ε * κ i) • 1) hkn
      (fun j => mul_pos (mul_pos hε (hκ i)) (h₁ j)) hle
    rw [curvatureSpeed_scale hk hkn h₁ (mul_pos hε (hκ i)), curvatureSpeed_one hkn,
      mul_right_comm] at H
    exact (le_inv_mul_iff₀ (mul_pos hε (Real.rpow_pos_of_pos (zero_lt_one.trans_le hc) _))).mpr H

/-- In a principal frame the trace of the linearization is DF(κ)[1]. This is the
quantity bounded by Λ in Lemma 5.1. -/
theorem curvatureSpeed_trace_le (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i) :
    fderiv ℝ (curvatureSpeed k) κ 1 ≤ ε⁻¹ := by
  have hle : (ε * curvatureSpeed k κ) • (1 : Fin n → ℝ) ≤ κ := fun i => by
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using
      (curvatureSpeed_comparison hk hkn hκ hε hpin i).1
  have h := monotone_fderiv_curvatureSpeed hkn hκ hle
  rw [map_smul, smul_eq_mul, curvatureSpeed_euler hk hkn hκ,
    mul_comm ε, mul_assoc] at h
  have h' := (mul_le_mul_iff_right₀ (curvatureSpeed_pos k hκ)).mp
    (h.trans_eq (mul_one _).symm)
  rw [← one_div, le_div_iff₀ hε, mul_comm]
  exact h'

/-- The contraction of the derivative of F with the square of the Weingarten map
in a principal frame, as in Lemmas 5.2 and 5.3. -/
theorem curvatureSpeed_square_bounds (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, κ j) ≤ κ i) :
    ε * (curvatureSpeed k κ)^2 ≤ fderiv ℝ (curvatureSpeed k) κ (fun i => (κ i)^2) ∧
    fderiv ℝ (curvatureSpeed k) κ (fun i => (κ i)^2) ≤
      (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * (curvatureSpeed k κ)^2 := by
  have h := curvatureSpeed_comparison hk hkn hκ hε hpin
  have hD := monotone_fderiv_curvatureSpeed hkn hκ
  let C := (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹
  have lower : (ε * curvatureSpeed k κ) • κ ≤ (fun i => (κ i)^2) := fun i => by
    simp only [sq]
    exact mul_le_mul_of_nonneg_right (h i).1 (hκ i).le
  have upper : (fun i => (κ i)^2) ≤ (C * curvatureSpeed k κ) • κ := fun i => by
    simp only [sq]
    exact mul_le_mul_of_nonneg_right (h i).2 (hκ i).le
  simpa only [map_smul, smul_eq_mul, curvatureSpeed_euler hk hkn hκ,
    sq, mul_assoc, C] using And.intro (hD lower) (hD upper)

end Differential

end

end ChristoffelMinkowski
