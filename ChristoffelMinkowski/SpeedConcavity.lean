module

public import ChristoffelMinkowski.NewtonInequality
public import ChristoffelMinkowski.PinchingTest
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Concavity and inverse concavity of the curvature speed

On the positive cone the Newton inequalities yield a supporting linear
function for the quotient in (1.8) and one for the kth root of pₖ.
In reciprocal coordinates the second inequality bounds the speed from
below. Differentiating at the two points of contact yields the Hessian
inequalities used in Proposition 3.1.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Pinching

open NewtonInequality

variable {n k : ℕ} {x y : Fin n → ℝ}

/-- The Hessian of the speed as a function of its principal curvatures. -/
def diagonalHessian (k : ℕ) (x v : Fin n → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (curvatureSpeed k)) x v v

private theorem speed_pow (hk : 0 < k) (hx : ∀ i, 0 < x i) :
    curvatureSpeed k x ^ k = pk n x / pk (n-k) x := by
  rw [curvatureSpeed, one_div, Real.rpow_inv_natCast_pow
    (div_pos (pk_pos le_rfl hx) (pk_pos (Nat.sub_le n k) hx)).le hk.ne']

private theorem speed_log_deriv (hk : 0 < k) (hx : ∀ i, 0 < x i) (y : Fin n → ℝ) :
    fderiv ℝ (curvatureSpeed k) x y =
      curvatureSpeed k x / k * (fderiv ℝ (pk n) x y / pk n x -
        fderiv ℝ (pk (n-k)) x y / pk (n-k) x) := by
  have hn := pk_pos le_rfl hx
  have hm := pk_pos (Nat.sub_le n k) hx
  have hd (j : ℕ) : HasDerivAt (fun t : ℝ => pk j (x + t • y)) (fderiv ℝ (pk j) x y) 0 :=
    (differentiable_pk j x).hasFDerivAt.hasLineDerivAt y
  have hQ : HasDerivAt (fun t : ℝ => pk n (x + t • y) / pk (n-k) (x + t • y))
      (pk n x / pk (n-k) x * (fderiv ℝ (pk n) x y / pk n x -
        fderiv ℝ (pk (n-k)) x y / pk (n-k) x)) 0 := by
    refine ((hd n).div (hd (n-k)) (by simpa using hm.ne')).congr_deriv ?_
    simp only [zero_smul, add_zero]
    field_simp
  have hdF : HasDerivAt (fun t : ℝ => curvatureSpeed k (x + t • y))
      (fderiv ℝ (curvatureSpeed k) x y) 0 :=
    (differentiableAt_curvatureSpeed k hx).hasFDerivAt.hasLineDerivAt y
  have hp := div_pos hn hm
  have h := hdF.unique (hQ.rpow_const (p := (1 : ℝ) / k) (Or.inl (by simpa using hp.ne')))
  simp only [zero_smul, add_zero] at h
  rw [h, Real.rpow_sub_one hp.ne', curvatureSpeed]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  field_simp

private theorem speed_tangent_equal (hk : 0 < k) (hkn : k ≤ n)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (he : curvatureSpeed k x = curvatureSpeed k y) :
    curvatureSpeed k x ≤ fderiv ℝ (curvatureSpeed k) x y := by
  have hgap (m : ℕ) (hm : m ≤ n) : gap m x y ≤ gap n x y := by
    induction hm using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (gap_succ hj hx hy).trans ih
  have he' : pk n x / pk (n-k) x = pk n y / pk (n-k) y := by
    rw [← speed_pow hk hx, ← speed_pow hk hy, he]
  have hlog : Real.log (pk n y / pk n x) = Real.log (pk (n-k) y / pk (n-k) x) := by
    apply congrArg Real.log
    rw [div_eq_div_iff (pk_pos le_rfl hx).ne' (pk_pos (Nat.sub_le n k) hx).ne']
    exact ((div_eq_div_iff (pk_pos (Nat.sub_le n k) hx).ne'
      (pk_pos (Nat.sub_le n k) hy).ne').mp he').symm.trans (mul_comm _ _)
  have hg := hgap (n-k) (Nat.sub_le n k)
  unfold gap at hg
  rw [hlog, Nat.cast_sub hkn] at hg
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [speed_log_deriv hk hx]
  calc
    _ = curvatureSpeed k x / k * k := (div_mul_cancel₀ _ hk'.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (div_pos (curvatureSpeed_pos k hx) hk').le

/-- The tangent plane to the speed at a positive vector lies above the
speed on the whole positive cone. -/
theorem curvature_tangent (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) : curvatureSpeed k y ≤ fderiv ℝ (curvatureSpeed k) x y := by
  let a := curvatureSpeed k x / curvatureSpeed k y
  have ha : 0 < a := div_pos (curvatureSpeed_pos k hx) (curvatureSpeed_pos k hy)
  have hF : a * curvatureSpeed k y = curvatureSpeed k x :=
    div_mul_cancel₀ _ (curvatureSpeed_pos k hy).ne'
  apply le_of_mul_le_mul_left _ ha
  rw [hF, ← smul_eq_mul, ← map_smul]
  exact speed_tangent_equal hk hkn hx (fun i => mul_pos ha (hy i))
    (by rw [curvatureSpeed_scale hk hkn hy ha, hF])

private theorem pk_radial (k : ℕ) (x : Fin n → ℝ) :
    fderiv ℝ (pk k) x x = k * pk k x := by
  have ha : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hd : HasFDerivAt (pk k) (fderiv ℝ (pk k) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact (differentiable_pk k x).hasFDerivAt
  have hp : HasDerivAt (fun a : ℝ => a ^ k * pk k x) (k * pk k x) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).pow k).mul_const (pk k x)
  exact ((hd.comp_hasDerivAt 1 ha).congr_of_eventuallyEq
    (Eventually.of_forall fun a => (pk_scale k a x).symm)).unique hp

private theorem inv_coords (hx : ∀ i, 0 < x i) : ∀ i, 0 < x⁻¹ i :=
  fun i => inv_pos.mpr (hx i)

private theorem normalize_inverse (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) :
    curvatureSpeed k x ^ k * pk k x⁻¹ = 1 := by
  have hp := pk_pos hkn (inv_coords hx)
  rw [curvatureSpeed_eq hkn hx]
  change (pk k x⁻¹ ^ (-(1 : ℝ) / k)) ^ k * _ = _
  rw [← Real.rpow_mul_natCast hp.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_neg_one]
  exact inv_mul_cancel₀ hp.ne'

/-- The derivative of the kth root of pₖ at the reciprocal vector,
multiplied by the square of the speed. -/
def dualLinear (k : ℕ) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (curvatureSpeed k x / ((k : ℝ) * pk k x⁻¹)) • fderiv ℝ (pk k) x⁻¹

private theorem dual_at_inverse (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) :
    dualLinear k x x⁻¹ = curvatureSpeed k x := by
  have hd := mul_pos (Nat.cast_pos.mpr hk : 0 < (k : ℝ)) (pk_pos hkn (inv_coords hx))
  rw [dualLinear, smul_apply, smul_eq_mul, pk_radial,
    div_mul_cancel₀ _ hd.ne']

/-- Supporting inequality for pₖ to the power 1/k in reciprocal variables. -/
private theorem dual_support (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    curvatureSpeed k x ^ 2 ≤ curvatureSpeed k y * dualLinear k x y⁻¹ := by
  let a := curvatureSpeed k y / curvatureSpeed k x
  have h₁ := curvatureSpeed_pos k hx
  have h₂ := curvatureSpeed_pos k hy
  have ha : 0 < a := div_pos h₂ h₁
  have he : pk k x⁻¹ = pk k (a • y⁻¹) := by
    apply mul_left_cancel₀ (pow_pos h₁ k).ne'
    rw [normalize_inverse hk hkn hx]
    change 1 = _ * pk k (fun i => a * y⁻¹ i)
    rw [pk_scale, ← mul_assoc, ← mul_pow, show curvatureSpeed k x * a = curvatureSpeed k y
      from mul_div_cancel₀ _ h₁.ne', normalize_inverse hk hkn hy]
  have haz : ∀ i, 0 < (a • y⁻¹) i := fun i => mul_pos ha (inv_coords hy i)
  have h := supporting hk hkn (inv_coords hx) haz he
  have hg := (gap_nonneg (hk.trans_le hkn) (inv_coords hx) haz).1
  have hd := pk_pos hkn (inv_coords hx)
  have hh : (k : ℝ) * pk k x⁻¹ ≤ a * fderiv ℝ (pk k) x⁻¹ y⁻¹ := by
    rw [map_smul, smul_eq_mul] at h
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hg) hd.le).trans h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [dualLinear, smul_apply, smul_eq_mul]
  unfold a at hh
  field_simp at hh ⊢
  linarith

private theorem dual_min (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) :
    2 * curvatureSpeed k x ≤ curvatureSpeed k y + dualLinear k x y⁻¹ := by
  apply le_of_mul_le_mul_left _ (curvatureSpeed_pos k hy)
  nlinarith only [dual_support hk hkn hx hy, sq_nonneg (curvatureSpeed k x - curvatureSpeed k y)]

private theorem line_pos (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (x + t • v) i := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun t : ℝ => x i + t * v i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact (hc.tendsto 0).eventually_const_lt (by simpa using hx i)

private theorem local_second {f d : ℝ → ℝ} {a : ℝ} (hm : IsLocalMin f 0)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (d t) t)
    (hdd : HasDerivAt d a 0) : 0 ≤ a := by
  let g := fun t => max (f 0) (f t)
  have he : g =ᶠ[𝓝 0] f := hm.mono fun _ h => max_eq_right h
  refine WeakLimit.second_nonneg (f := g) (fun t => ?_) ?_ hdd
  · rw [he.self_of_nhds]
    exact le_max_left _ _
  · filter_upwards [hd, he.eventuallyEq_nhds] with t ht he'
    exact ht.congr_of_eventuallyEq he'

private theorem speed_line (k : ℕ) (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    ∃ d : ℝ → ℝ, d 0 = fderiv ℝ (curvatureSpeed k) x v ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => curvatureSpeed k (x + s • v)) (d t) t) ∧
      HasDerivAt d (diagonalHessian k x v) 0 := by
  let d := fun t : ℝ => fderiv ℝ (curvatureSpeed k) (x + t • v) v
  refine ⟨d, by simp [d], ?_, ?_⟩
  · filter_upwards [line_pos hx v] with t ht
    have hc : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (differentiableAt_curvatureSpeed k ht).hasFDerivAt.comp_hasDerivAt _ hc
  · have hD : DifferentiableAt ℝ (fderiv ℝ (curvatureSpeed k)) x :=
      ((contDiffAt_curvatureSpeed k hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have h : HasDerivAt (fun t : ℝ => fderiv ℝ (curvatureSpeed k) (x + t • v))
        (fderiv ℝ (fderiv ℝ (curvatureSpeed k)) x v) 0 := hD.hasFDerivAt.hasLineDerivAt v
    simpa only [d, diagonalHessian, map_zero, add_zero] using h.clm_apply (hasDerivAt_const _ v)

/-- Concavity of the curvature quotient in the diagonal variables. -/
theorem curvature_concave (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (v : Fin n → ℝ) : diagonalHessian k x v ≤ 0 := by
  let L := fderiv ℝ (curvatureSpeed k) x
  let g := fun t : ℝ => L (x + t • v) - curvatureSpeed k (x + t • v)
  have hm : IsLocalMin g 0 := by
    filter_upwards [line_pos hx v] with t ht
    simp only [g, zero_smul, add_zero, L, curvatureSpeed_euler hk hkn hx, sub_self]
    exact sub_nonneg.mpr (curvature_tangent hk hkn hx ht)
  obtain ⟨d, _, hd, hd'⟩ := speed_line k hx v
  apply sub_nonneg.mp
  refine local_second hm ?_ ((hasDerivAt_const 0 (L v)).sub hd')
  filter_upwards [hd] with t ht
  have hc : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (L.hasFDerivAt.comp_hasDerivAt t hc).sub ht

private theorem inverse_line (hx : ∀ i, 0 < x i) (v : Fin n → ℝ) :
    ∃ d : ℝ → Fin n → ℝ, d 0 = -(fun i => v i / x i ^ 2) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => (x + s • v)⁻¹) (d t) t) ∧
      HasDerivAt d (fun i => 2 * v i ^ 2 / x i ^ 3) 0 := by
  let d := fun (t : ℝ) (i : Fin n) => -v i / (x i + t * v i) ^ 2
  have hc (i : Fin n) (t : ℝ) : HasDerivAt (fun s : ℝ => x i + s * v i) (v i) t := by
    simpa using ((hasDerivAt_id' t).mul_const (v i)).const_add (x i)
  refine ⟨d, ?_, ?_, ?_⟩
  · funext i
    simp [d, neg_div]
  · filter_upwards [line_pos hx v] with t ht
    exact hasDerivAt_pi.mpr fun i => (hc i t).inv (ht i).ne'
  · apply hasDerivAt_pi.mpr
    intro i
    have h := hx i
    refine ((hasDerivAt_const _ (-v i)).div ((hc i 0).pow 2) (by simp [h.ne'])).congr_deriv ?_
    simp only [Pi.pow_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring

/-- At the contact point the first derivatives agree. The second derivative
of the reciprocal coordinates contributes the additional quadratic term. -/
theorem dual_contact (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (v : Fin n → ℝ) :
    fderiv ℝ (curvatureSpeed k) x v = dualLinear k x (fun i => v i / x i ^ 2) ∧
    0 ≤ diagonalHessian k x v + dualLinear k x (fun i => 2 * v i ^ 2 / x i ^ 3) := by
  let L := dualLinear k x
  let g := fun t : ℝ => curvatureSpeed k (x + t • v) + L (x + t • v)⁻¹
  have hm : IsLocalMin g 0 := by
    filter_upwards [line_pos hx v] with t ht
    simp only [g, zero_smul, add_zero, L, dual_at_inverse hk hkn hx, ← two_mul]
    exact dual_min hk hkn hx ht
  obtain ⟨d, hd₀, hd, hd'⟩ := speed_line k hx v
  obtain ⟨D, hD₀, hD, hD'⟩ := inverse_line hx v
  have hj : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (d t + L (D t)) t := by
    filter_upwards [hd, hD] with t ht hT
    exact ht.add (L.hasFDerivAt.comp_hasDerivAt _ hT)
  have he := hm.hasDerivAt_eq_zero hj.self_of_nhds
  rw [hd₀, hD₀, map_neg, ← sub_eq_add_neg] at he
  exact ⟨sub_eq_zero.mp he, local_second hm hj (hd'.add (L.hasFDerivAt.comp_hasDerivAt _ hD'))⟩

/-- Inverse concavity in the diagonal variables. -/
theorem curvature_inverse_concave (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (v : Fin n → ℝ) :
    -(2 * ∑ p, fderiv ℝ (curvatureSpeed k) x (Pi.single p 1) * (v p)^2 / x p) ≤
      diagonalHessian k x v := by
  let w := fun i => 2 * v i ^ 2 / x i
  have he : (fun i => w i / x i ^ 2) = fun i => 2 * v i ^ 2 / x i ^ 3 := by
    funext i
    unfold w
    field_simp [hx i]
  have h := (dual_contact hk hkn hx v).2
  rw [← he, ← (dual_contact hk hkn hx w).1] at h
  have hw : w = ∑ i, w i • (Pi.single i 1 : Fin n → ℝ) := by
    funext i
    simp [Pi.single_apply]
  have hs : fderiv ℝ (curvatureSpeed k) x w =
       2 * ∑ p, fderiv ℝ (curvatureSpeed k) x (Pi.single p 1) * (v p)^2 / x p := by
    rw [hw, map_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    unfold w
    ring
  rw [hs] at h
  linarith

private theorem pk_entry (k : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (pk (k+1)) x (Pi.single i 1) = P (univ.erase i) k x := by
  let d : Fin n → ℝ := Pi.single i 1
  have he (t : ℝ) (m : ℕ) : P (univ.erase i) m (x + t • d) = P (univ.erase i) m x := by
    refine sum_congr rfl fun s hs => prod_congr rfl fun j hj => ?_
    have hji := (mem_erase.mp ((mem_powersetCard.mp hs).1 hj)).1
    simp [d, hji]
  have h (t : ℝ) : pk (k+1) (x + t • d) =
      P (univ.erase i) (k+1) x + (x i + t) * P (univ.erase i) k x := by
    have H := P_insert k (x + t • d) (notMem_erase i univ)
    rw [insert_erase (mem_univ i), he, he] at H
    simpa only [Pi.add_apply, Pi.smul_apply, d, Pi.single_eq_same, smul_eq_mul, mul_one]
      using! H
  have hd : HasDerivAt (fun t : ℝ => pk (k+1) (x + t • d))
      (fderiv ℝ (pk (k+1)) x d) 0 :=
    (differentiable_pk _ x).hasFDerivAt.hasLineDerivAt d
  rw [funext h] at hd
  refine hd.unique ?_
  simpa only [one_mul] using
    ((((hasDerivAt_id' (0 : ℝ)).const_add (x i)).mul_const (P (univ.erase i) k x)).const_add
      (P (univ.erase i) (k+1) x))

private theorem curvature_entry (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (i : Fin n) :
    fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) =
      (curvatureSpeed k x / ((k : ℝ) * pk k x⁻¹)) *
        (x⁻¹ i ^ 2 * P (univ.erase i) (k-1) x⁻¹) := by
  have hd := (dual_contact hk hkn hx (Pi.single i 1)).1
  have hdir : (fun j => (Pi.single i 1 : Fin n → ℝ) j / x j ^ 2) =
      x⁻¹ i ^ 2 • (Pi.single i 1 : Fin n → ℝ) := by
    funext j
    by_cases h : j = i
    · simp [h, one_div]
    · simp [h]
  have he : fderiv ℝ (pk k) x⁻¹ (Pi.single i 1) = P (univ.erase i) (k-1) x⁻¹ := by
    simpa only [Nat.sub_add_cancel hk] using pk_entry (k-1) x⁻¹ i
  rw [hd, hdir, dualLinear, smul_apply, smul_eq_mul, map_smul, smul_eq_mul, he]

private theorem speed_coefficient_pos (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) :
    0 < curvatureSpeed k x / ((k : ℝ) * pk k x⁻¹) :=
  div_pos (curvatureSpeed_pos k hx) (mul_pos (Nat.cast_pos.mpr hk) (pk_pos hkn (inv_coords hx)))

/-- The linearization is strictly elliptic in every principal direction. -/
theorem curvature_elliptic (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) (i : Fin n) :
    0 < fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) := by
  rw [curvature_entry hk hkn hx i]
  refine mul_pos (speed_coefficient_pos hk hkn hx)
    (mul_pos (sq_pos_of_pos (inv_coords hx i)) (P_pos ?_ (inv_coords hx)))
  rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  exact Nat.sub_le_sub_right hkn 1

private theorem deleted_order (k : ℕ) (hx : ∀ i, 0 < x i) (i j : Fin n) (h : x j ≤ x i) :
    P (univ.erase i) k x ≤ P (univ.erase j) k x ∧
    x j ^ 2 * P (univ.erase j) k x ≤ x i ^ 2 * P (univ.erase i) k x := by
  by_cases hij : i = j
  · subst j
    exact ⟨le_rfl, le_rfl⟩
  have hsq := pow_le_pow_left₀ (hx j).le h 2
  cases k with
  | zero => simpa [P] using hsq
  | succ k =>
    let s := (univ.erase i).erase j
    have he₁ : P (univ.erase i) (k+1) x = P s (k+1) x + x j * P s k x := by
      have hh := P_insert k x (notMem_erase j (univ.erase i))
      rwa [insert_erase (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)] at hh
    have he₂ : P (univ.erase j) (k+1) x = P s (k+1) x + x i * P s k x := by
      have hh := P_insert k x (notMem_erase i (univ.erase j))
      rwa [insert_erase (mem_erase.mpr ⟨hij, mem_univ i⟩), erase_right_comm] at hh
    have hp (m) : 0 ≤ P s m x :=
      sum_nonneg fun _ _ => prod_nonneg fun l _ => (hx l).le
    rw [he₁, he₂]
    refine ⟨add_le_add_right (mul_le_mul_of_nonneg_right h (hp k)) _, ?_⟩
    rw [mul_add, mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right hsq (hp (k+1))) ?_
    have hm := mul_le_mul_of_nonneg_right h
      (mul_nonneg (mul_pos (hx i) (hx j)).le (hp k))
    linarith only [hm]

/-- The diagonal coefficients decrease as the principal curvature increases. -/
theorem curvature_derivative_anti (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (i j : Fin n) (h : x i ≤ x j) :
    fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) ≥
      fderiv ℝ (curvatureSpeed k) x (Pi.single j 1) := by
  rw [curvature_entry hk hkn hx, curvature_entry hk hkn hx]
  exact mul_le_mul_of_nonneg_left
    (deleted_order (k-1) (inv_coords hx) i j ((inv_le_inv₀ (hx j) (hx i)).mpr h)).2
    (speed_coefficient_pos hk hkn hx).le

/-- After multiplication by the square of the corresponding curvature
the order of the diagonal coefficients is reversed. -/
theorem curvature_derivative_weighted (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (i j : Fin n) (h : x i ≤ x j) :
    fderiv ℝ (curvatureSpeed k) x (Pi.single i 1) * x i ^ 2 ≤
      fderiv ℝ (curvatureSpeed k) x (Pi.single j 1) * x j ^ 2 := by
  have he (m : Fin n) :
      fderiv ℝ (curvatureSpeed k) x (Pi.single m 1) * x m ^ 2 =
        curvatureSpeed k x / ((k : ℝ) * pk k x⁻¹) * P (univ.erase m) (k-1) x⁻¹ := by
    rw [curvature_entry hk hkn hx, mul_assoc, mul_comm _ (x m ^ 2), ← mul_assoc (x m ^ 2),
      Pi.inv_apply, ← mul_pow, mul_inv_cancel₀ (hx m).ne', one_pow, one_mul]
  rw [he, he]
  exact mul_le_mul_of_nonneg_left
    (deleted_order (k-1) (inv_coords hx) i j ((inv_le_inv₀ (hx j) (hx i)).mpr h)).1
    (speed_coefficient_pos hk hkn hx).le

end ChristoffelMinkowski.Pinching
