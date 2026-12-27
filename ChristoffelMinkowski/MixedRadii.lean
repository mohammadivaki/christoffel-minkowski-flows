module

public import ChristoffelMinkowski.NewtonInequality
public import ChristoffelMinkowski.MinkowskiIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of two forms of principal radii

A change of orthonormal frame acts on diagonal entries by a doubly
stochastic matrix. For the polynomial of degree two the difference of
the two linearizations measures the squared norm of the difference
of the forms when their traces agree.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.NewtonInequality

variable {n : ℕ} (x y : Fin n → ℝ)

theorem twice_pk_two :
    2 * pk 2 x = (pk 1 x)^2 - ∑ i, x i ^ 2 := by
  have h := sum_marked univ 1 x
  have he (i : Fin n) : P (univ.erase i) 1 x = pk 1 x - x i := by
    rw [pk_one]
    simp [P, powersetCard_one]
  change 2 * P univ (1 + 1) x = _
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, h]
  simp_rw [he, mul_sub, ← sq, sum_sub_distrib, ← Finset.sum_mul, pk_one, sq]

theorem dpk_one : fderiv ℝ (pk 1) x y = pk 1 y := by
  have h : HasDerivAt (fun t : ℝ => pk 1 (x + t • y)) (pk 1 y) 0 := by
    simpa [pk_one, Finset.sum_add_distrib, Finset.mul_sum] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const (pk 1 y)).const_add (pk 1 x))
  exact ((differentiable_pk 1 x).hasFDerivAt.hasLineDerivAt y).unique h

theorem dpk_two : fderiv ℝ (pk 2) x y = pk 1 x * pk 1 y - ∑ i, x i * y i := by
  have hd (j : ℕ) : HasDerivAt (fun t : ℝ => pk j (x + t • y)) (fderiv ℝ (pk j) x y) 0 :=
    (differentiable_pk j x).hasFDerivAt.hasLineDerivAt y
  have hs (i : Fin n) : HasDerivAt (fun t : ℝ => ((x + t • y) i)^2) (2 * (x i * y i)) 0 := by
    simpa [mul_assoc] using! ((((hasDerivAt_id' (0 : ℝ)).mul_const (y i)).const_add (x i)).pow 2)
  have he := ((hd 1).pow 2).sub (HasDerivAt.fun_sum (u := univ) fun i _ => hs i)
  have heq : (fun t : ℝ => 2 * pk 2 (x + t • y)) =
      (fun t => pk 1 (x + t • y) ^ 2) - (fun t => ∑ i, ((x + t • y) i)^2) :=
    funext fun _ => twice_pk_two _
  have h := (((hd 2).const_mul 2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => (congrFun heq t).symm)).unique he
  simp only [zero_smul, add_zero, dpk_one, ← Finset.mul_sum, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (e f : OrthonormalBasis (Fin n) ℝ V)

def transition : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪f j, e i⟫ ^ 2

theorem transition_stochastic : transition e f ∈ doublyStochastic ℝ (Fin n) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => sq_nonneg _, fun i => ?_, fun j => ?_⟩
  · simpa only [e.norm_eq_one, one_pow, transition, of_apply] using f.sum_sq_inner_right (e i)
  · simpa only [f.norm_eq_one, one_pow, transition, of_apply] using e.sum_sq_inner_left (f j)

def discrepancy : ℝ := ∑ i, ∑ j, (x i - y j)^2 * transition e f i j

theorem discrepancy_nonneg : 0 ≤ discrepancy x y e f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem discrepancy_split :
    discrepancy x y e f =
      ((∑ i, x i * x i) - ∑ i, x i * (transition e f *ᵥ y) i) +
      ((∑ j, y j * y j) - ∑ j, y j * (transition f e *ᵥ x) j) := by
  have hrow (x y : Fin n → ℝ) (e f : OrthonormalBasis (Fin n) ℝ V) (i : Fin n) :
      x i * x i - x i * (transition e f *ᵥ y) i =
        ∑ j, x i * (x i - y j) * transition e f i j := by
    have hs := sum_row_of_mem_doublyStochastic (transition_stochastic e f) i
    change x i * x i - x i * (∑ j, transition e f i j * y j) = _
    simp_rw [mul_sub, sub_mul, sum_sub_distrib, ← Finset.mul_sum, hs, mul_one]
    rw [Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [hrow]
  rw [Finset.sum_comm (f := fun j i => y j * (y j - x i) * transition f e j i),
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [transition, of_apply, real_inner_comm (e i) (f j)]
  ring

theorem discrepancy_eq (he : pk 1 x = pk 1 y) :
    discrepancy x y e f = (fderiv ℝ (pk 2) x (transition e f *ᵥ y) - fderiv ℝ (pk 2) x x) +
      (fderiv ℝ (pk 2) y (transition f e *ᵥ x) - fderiv ℝ (pk 2) y y) := by
  have hp (e f : OrthonormalBasis (Fin n) ℝ V) (z : Fin n → ℝ) :
      pk 1 (transition e f *ᵥ z) = pk 1 z := by
    rw [pk_one, pk_one, sum_mulVec_of_mem_doublyStochastic (transition_stochastic e f)]
  simp_rw [discrepancy_split, dpk_two, hp, he]
  ring

/-- Zero discrepancy forces equality of the quadratic forms, with no
choice of a common basis inside a repeated eigenspace. -/
theorem forms_eq (hz : discrepancy x y e f = 0) (w : V) :
    ∑ i, x i * ⟪e i, w⟫ ^ 2 = ∑ j, y j * ⟪f j, w⟫ ^ 2 := by
  have h (i j) : (x i - y j) * ⟪f j, e i⟫ = 0 := by
    have h₀ (a b) : 0 ≤ (x a - y b)^2 * transition e f a b :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h₁ := (sum_eq_zero_iff_of_nonneg
      (fun a _ => sum_nonneg fun b _ => h₀ a b)).mp hz i (mem_univ _)
    have h₂ := (sum_eq_zero_iff_of_nonneg (fun b _ => h₀ i b)).mp h₁ j (mem_univ _)
    exact sq_eq_zero_iff.mp (by rw [mul_pow]; exact h₂)
  calc
    _ = ∑ i, ∑ j, x i * ⟪e i, w⟫ * (⟪e i, f j⟫ * ⟪f j, w⟫) := by
      simp_rw [← Finset.mul_sum, f.sum_inner_mul_inner, sq, mul_assoc]
    _ = ∑ j, ∑ i, y j * ⟪f j, w⟫ * (⟪f j, e i⟫ * ⟪e i, w⟫) := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [real_inner_comm (f j) (e i)]
      have hh := congrArg (· * (⟪e i, w⟫ * ⟪f j, w⟫)) (h i j)
      linarith
    _ = _ := by simp_rw [← Finset.mul_sum, e.sum_inner_mul_inner, sq, mul_assoc]

end ChristoffelMinkowski.NewtonInequality
