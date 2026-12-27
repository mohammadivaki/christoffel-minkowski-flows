module

public import ChristoffelMinkowski.RadialRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The contraction of a difference of Hessians in Lemma 6.2

The linearized operator on the segment is bounded on rank-one forms.
By polarization this suffices to control its value on any symmetric
matrix in terms of its entries.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical

variable {n : ℕ} {l L M : ℝ} {A : Mat n →L[ℝ] ℝ}

def pair (i j : Fin n) :=
  rankOne (direction i + direction j) - rankOne (direction i - direction j)

theorem pair_apply (i j k r : Fin n) :
    pair i j k r = 2 * direction i k * direction j r + 2 * direction i r * direction j k := by
  simp only [pair,Pi.sub_apply,rankOne,Pi.add_apply]
  ring

theorem expand (H : Mat n) (hs : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, H i j • pair i j) = (4:ℝ) • H := by
  funext k r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pair_apply,mul_add,
    Finset.sum_add_distrib,direction,Pi.single_apply,mul_ite,mul_zero,
    mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [hs k r]
  ring

theorem pair_bound (hl : 0 < l)
    (he : ∀ q : Fin n → ℝ, A (rankOne q) ∈ Icc (l * ∑ i, q i ^ 2) (L * ∑ i, q i ^ 2))
    (i j : Fin n) : |A (pair i j)| ≤ |L| * 4 := by
  have hh (q : Fin n → ℝ) : |A (rankOne q)| ≤ |L| * ∑ k, q k ^ 2 := by
    have hq : 0 ≤ ∑ k, q k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [abs_of_nonneg ((mul_nonneg hl.le hq).trans (he q).1)]
    exact (he q).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hq)
  rw [pair,map_sub]
  refine (abs_sub _ _).trans ((add_le_add (hh _) (hh _)).trans_eq ?_)
  rw [← mul_add,← Finset.sum_add_distrib]
  congr 1
  have he' (k : Fin n) :
      (direction i + direction j) k ^ 2 + (direction i - direction j) k ^ 2 =
        2 * direction i k ^ 2 + 2 * direction j k ^ 2 := by
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  simp only [he',Finset.sum_add_distrib]
  norm_num [direction,Pi.single_apply,ite_pow]

theorem matrix_bound (hl : 0 < l)
    (he : ∀ q : Fin n → ℝ, A (rankOne q) ∈ Icc (l * ∑ i, q i ^ 2) (L * ∑ i, q i ^ 2))
    {H : Mat n} (hs : ∀ i j, H i j = H j i)
    (hH : ∀ i j, |H i j| ≤ M) :
    |A H| ≤ n * (n * (M * |L|)) := by
  have hh : |A ((4:ℝ) • H)| ≤ n * (n * (M * (|L| * 4))) := by
    rw [← expand H hs, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hb (i : Fin n) : |A (∑ j, H i j • pair i j)| ≤ n * (M * (|L| * 4)) := by
      rw [map_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hc (j) : |A (H i j • pair i j)| ≤ M * (|L| * 4) := by
        rw [map_smul,smul_eq_mul,abs_mul]
        exact mul_le_mul (hH i j) (pair_bound hl he i j) (abs_nonneg _) ((abs_nonneg _).trans (hH i j))
      simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => hc j
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at hh
  linarith only [hh]

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
