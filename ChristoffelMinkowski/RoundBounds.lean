module

public import ChristoffelMinkowski.RoundCoefficients
public import ChristoffelMinkowski.ChartGeometry

/-!
# Coefficient bounds independent of the graph and of the final time
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.Coeff

open Spherical Newton

variable {n k : ℕ} {u ν : Ambient n} {a e : Fin n → Ambient n} {d κ grad : Fin n → ℝ}
    {r l L K G b : ℝ} {P : Bounds}

theorem dot {x y : Ambient n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪x,y⟫| ≤ 1 := (abs_real_inner_le_norm x y).trans_eq (by rw [hx,hy,one_mul])

theorem sum_bound {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ b) :
    |∑ i, f i| ≤ n * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

theorem lower_order (ha : Frame u a) (he : Frame ν e) (hr : |r| ≤ b)
    (hd : ∀ i, |d i| ≤ L) (hk : ∀ i, |κ i| ≤ K) (hg : ∀ i, |grad i| ≤ G)
    (j : Fin n) :
    |C r u ν d κ e a j| ≤ n * (L * (2 * b^2 + K * b)) ∧
      |R r grad e a j| ≤ n * (b * G) ∧ |N r ν a j| ≤ b := by
  have hn : |N r ν a j| ≤ b := by
    rw [N,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (dot (ha.norm_dir j) he.unit)).trans hr
  have hx i := dot (ha.norm_dir j) (he.norm_dir i)
  have hy i := dot ha.unit (he.norm_dir i)
  have hb := (abs_nonneg r).trans hr
  refine ⟨sum_bound fun i => ?_,sum_bound fun i => ?_,hn⟩
  · rw [abs_mul]
    refine mul_le_mul (hd i) ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
      ((abs_nonneg _).trans (hd i))
    · rw [abs_mul,abs_neg,abs_mul,abs_mul,abs_of_pos zero_lt_two,abs_pow]
      exact (mul_le_of_le_one_right (by positivity) (hx i)).trans
        ((mul_le_of_le_one_right (by positivity) (hy i)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hr 2) zero_le_two))
    · rw [abs_mul]
      exact mul_le_mul (hk i) hn (abs_nonneg _) ((abs_nonneg _).trans (hk i))
  · rw [abs_mul,abs_mul]
    exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (hx i)).trans hr)
      (hg i) (abs_nonneg _) hb

def lower (P : Bounds) (l : ℝ) :=
  l * P.D⁻¹ ^ 2 * (2 * P.δ / P.D) ^ 2

def upper (P : Bounds) (n k : ℕ) (U L H : ℝ) :=
  let b := (2 * P.δ)⁻¹
  max (L * b^2) (max (n * (L * (2*b^2 + kBound P n k U * b)))
    (max (n * (b * P.G)) (max b H)))

theorem lower_pos (P : Bounds) (hl : 0 < l) : 0 < lower P l := by
  have := P.diameter_pos
  have := P.radius_pos
  unfold lower
  positivity

theorem upper_pos (P : Bounds) (n k : ℕ) (U L H : ℝ) : 0 < upper P n k U L H :=
  lt_of_lt_of_le (inv_pos.mpr (mul_pos zero_lt_two P.radius_pos))
    (((le_max_left _ _).trans (le_max_right _ _)).trans
      ((le_max_right _ _).trans (le_max_right _ _)))

theorem principal (ha : Frame u a) (he : Frame ν e) (hr : r ∈ Icc P.D⁻¹ (2 * P.δ)⁻¹)
    (hν : 2 * P.δ / P.D ≤ ⟪u,ν⟫) (hl : 0 < l) (hL : 0 < L)
    (hd : ∀ i, d i ∈ Icc l L) (j : Fin n) :
    symbolEntry (weights r d) e a j ∈ Icc (lower P l) (L * (2 * P.δ)⁻¹ ^ 2) := by
  have hD := P.diameter_pos
  have hδ := P.radius_pos
  have hr' := (inv_pos.mpr hD).trans_le hr.1
  have hw (i) : weights r d i ∈ Icc (l * P.D⁻¹ ^ 2) (L * (2 * P.δ)⁻¹ ^ 2) :=
    ⟨mul_le_mul (hd i).1 (pow_le_pow_left₀ (by positivity) hr.1 2)
       (sq_nonneg _) (hl.trans_le (hd i).1).le,
     mul_le_mul (hd i).2 (pow_le_pow_left₀ hr'.le hr.2 2) (sq_nonneg _) hL.le⟩
  have hb := diagonal_bounds ha he (by positivity) (by positivity) hw j
  rw [real_inner_comm u ν] at hb
  exact ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hν 2)
    (by positivity)).trans hb.1,hb.2⟩

end ChristoffelMinkowski.Continuation.Radial.Coeff
