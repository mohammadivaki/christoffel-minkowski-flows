module

public import ChristoffelMinkowski.GuanMaCommutator
public import ChristoffelMinkowski.StrongMinimum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Guan and Ma, Proposition 3.2

We prove the upper bound in (3.2). The tangent inequality for the
normalized k-th root of the density gives (3.6) by second differentiation
along great circles at a point of contact. The spherical commutator and
the maximum principle then bound the sum of the principal radii.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Matrix
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton NewtonInequality

variable {n k : ℕ} {x y : Fin n → ℝ} {a : ℝ}

def normalizedRoot (n k : ℕ) (a : ℝ) : ℝ := (a / (n.choose k : ℝ)) ^ (k : ℝ)⁻¹

theorem root_pos (hkn : k ≤ n) (ha : 0 < a) : 0 < normalizedRoot n k a :=
  Real.rpow_pos_of_pos (div_pos ha (Nat.cast_pos.mpr (Nat.choose_pos hkn))) _

private theorem root_pow (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) :
    normalizedRoot n k a ^ k = a / (n.choose k : ℝ) :=
  Real.rpow_inv_natCast_pow (div_pos ha (Nat.cast_pos.mpr (Nat.choose_pos hkn))).le hk.ne'

/-- The diagonal linearization of the normalized root. -/
def linear (k : ℕ) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  (normalizedRoot n k (pk k x) / ((k : ℝ) * pk k x)) • fderiv ℝ (pk k) x

private theorem linear_mono (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) :
    Monotone (linear k x) := by
  intro u v huv
  rw [← sub_nonneg, ← map_sub]
  have he : (∑ i, (v i - u i) • (Pi.single i 1 : Fin n → ℝ)) = v - u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h := pk_pos hkn hx
  rw [← he, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul, smul_eq_mul, linear, smul_apply, smul_eq_mul]
  exact mul_nonneg (sub_nonneg.mpr (huv i)) (mul_nonneg
    (div_pos (root_pos hkn h) (mul_pos (Nat.cast_pos.mpr hk) h)).le
    (pk_partial_pos hk (fun i => (hx i).le) h i).le)

theorem linear_self (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) :
    linear k x x = normalizedRoot n k (pk k x) := by
  have h := pk_pos hkn hx
  have hd := (differentiable_pk k x).hasFDerivAt
  have he := hd.apply_self_eq_smul_of_eventuallyEq ((hasDerivAt_id' (1 : ℝ)).pow k)
    (Eventually.of_forall fun a => pk_scale k a x)
  simp only [one_pow, mul_one, smul_eq_mul] at he
  rw [linear, smul_apply, smul_eq_mul, he,
    div_mul_cancel₀ _ (mul_pos (Nat.cast_pos.mpr hk) h).ne']

/-- The supporting plane of G bounds its value on another form, written
in the fixed frame via the squared change-of-basis matrix. -/
theorem linear_supporting (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ doublyStochastic ℝ (Fin n)) :
    normalizedRoot n k (pk k y) ≤ linear k x (M *ᵥ y) := by
  have hp := pk_pos hkn hx
  have hq := pk_pos hkn hy
  have hr := root_pos hkn hp
  have hs := root_pos hkn hq
  let c := normalizedRoot n k (pk k x) / normalizedRoot n k (pk k y)
  have hc : 0 < c := div_pos hr hs
  have hz (i) : 0 < (c • y) i := mul_pos hc (hy i)
  have he : pk k x = pk k (c • y) := by
    rw [show pk k (c • y) = c ^ k * pk k y from pk_scale k c y]
    have hb : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    rw [show c = _ from rfl, div_pow, root_pow hk hkn hp, root_pow hk hkn hq]
    field_simp
  have h := matrix_supporting hk hkn hx hz he hM
  have h₀ : (k : ℝ) * pk k x ≤ fderiv ℝ (pk k) x (c • (M *ᵥ y)) := by
    rw [← Matrix.mulVec_smul]
    exact (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (gap_nonneg (hk.trans_le hkn) hx hz).1) hp.le).trans h
  have h₁ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [map_smul, smul_eq_mul] at h₀
  rw [linear, smul_apply, smul_eq_mul]
  unfold c at h₀
  field_simp at h₀ ⊢
  linarith

theorem linear_one (hk : 0 < k) (hkn : k ≤ n) (hx : ∀ i, 0 < x i) :
    1 ≤ linear k x 1 := by
  have hp : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have h := linear_supporting hk hkn hx (fun _ => zero_lt_one)
    (show (1 : Matrix (Fin n) (Fin n) ℝ) ∈ doublyStochastic ℝ (Fin n) from one_mem _)
  rw [one_mulVec, pk_const, normalizedRoot, one_pow, mul_one, div_self hp.ne', Real.one_rpow] at h
  exact h

namespace Parallel

variable (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (j : Fin n)

def second (j i : Fin n) : ℝ := twice (component B u j i)

private theorem diff :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (component B u j i) (deriv (component B u j i) t) t := by
  apply eventually_all.mpr
  intro i
  filter_upwards [((smooth B u j i).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
    (by simp)] with t ht
  exact (ht.differentiableAt one_ne_zero).hasDerivAt

private theorem diff_two (i : Fin n) :
    HasDerivAt (deriv (component B u j i)) (second B u j i) 0 :=
  (((smooth B u j i).derivWithin (m := ∞) (by simp)).differentiableAt (by simp)).hasDerivAt

/-- At a maximum of H each diagonal entry satisfies ΔWᵢᵢ ≤ n Wᵢᵢ − H. -/
theorem trace_max (hm : ∀ v, pk 1 (B.radii v) ≤ pk 1 (B.radii u)) :
    ∑ j, second B u j ≤ (n : ℝ) • B.radii u - pk 1 (B.radii u) • (1 : Fin n → ℝ) := by
  intro i
  have hn : (∑ j, second B u i j) ≤ 0 := by
    refine neg_nonneg.mp (WeakLimit.second_nonneg
      (f := fun t => -(∑ j, component B u i j t))
      (d := fun t => -(∑ j, deriv (component B u i j) t)) ?_ ?_ ?_)
    · intro t
      rw [trace, trace, point_zero, neg_le_neg_iff]
      exact hm _
    · filter_upwards [diff B u i] with t ht
      exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ht j).neg
    · exact (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => diff_two B u i j).neg
  have he (j) : second B u j i = second B u i j + (B.radii u i - B.radii u j) := by
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (commutator B u j i)
  simp only [Finset.sum_apply, he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pk_one,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
  exact add_le_of_nonpos_left hn

/-- Tangency of the two scalar functions at t = 0 gives the directional
form of (3.6), including points of repeated eigenvalues. -/
theorem root_second {f : Ambient n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hs : B.Strict) (hf : Smooth f)
    (he : ∀ v : Directions n, normalizedRoot n k (pk k (B.radii v)) = f v.val) :
    fderiv ℝ (fderiv ℝ f) u.val (direction B u j) (direction B u j) -
      fderiv ℝ f u.val u.val ≤ linear k (B.radii u) (second B u j) := by
  let L := linear k (B.radii u)
  obtain ⟨d,hd,hdd⟩ := WeakLimit.hasRadius_ambient u (axis B u j) (perpendicular B u j) (hf u)
  rw [WeakLimit.radius, add_sub_cancel_right] at hdd
  refine sub_nonneg.mp (WeakLimit.second_nonneg
    (f := fun t => L (fun i => component B u j i t) - f (point B u j t).val)
    (d := fun t => L (fun i => deriv (component B u j i) t) - d t) ?_ ?_ ?_)
  · intro t
    obtain ⟨M,hM,hM'⟩ := matrix B u j t
    have h₀ : (fun i => component B u j i 0) = B.radii u := funext (component_zero B u j)
    rw [h₀, point_zero, show L (B.radii u) = _ from linear_self hk hkn (hs u), he, sub_self,
      sub_nonneg, hM', ← he]
    exact linear_supporting hk hkn (hs u) (hs _) hM
  · filter_upwards [diff B u j,hd] with t ht ht'
    exact (L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr ht)).sub ht'
  · exact (L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr (diff_two B u j))).sub hdd

end Parallel

/-- The upper estimate of (3.2) with the spherical Laplacian evaluated
in the principal frame at a point of maximum trace. -/
theorem trace_estimate {B : WeakLimit.Support (Ambient n) n} {f : Ambient n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hs : B.Strict) (hf : Smooth f)
    (he : ∀ v : Directions n, normalizedRoot n k (pk k (B.radii v)) = f v.val) :
    ∃ u : Directions n, ∀ v : Directions n, pk 1 (B.radii v) ≤
      n * f u.val - ∑ j, (fderiv ℝ (fderiv ℝ f) u.val (direction B u j) (direction B u j) -
        fderiv ℝ f u.val u.val) := by
  let _ : Nonempty (Directions n) := directions_nonempty _
  obtain ⟨u,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((continuous_pk 1).comp B.continuous_radii).continuousOn
  have hmax (v) : pk 1 (B.radii v) ≤ pk 1 (B.radii u) := hm (Set.mem_univ v)
  have htt := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    Parallel.root_second B u j hk hkn hs hf he)
  rw [← map_sum] at htt
  have h := htt.trans (linear_mono hk hkn (hs u) (Parallel.trace_max B u hmax))
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, linear_self hk hkn (hs u), he] at h
  have h₁ := mul_le_mul_of_nonneg_left (linear_one hk hkn (hs u))
    (pk_pos (k := 1) (hk.trans_le hkn) (hs u)).le
  exact ⟨u,fun v => (hmax v).trans (by linarith)⟩

end ChristoffelMinkowski.GuanMa
