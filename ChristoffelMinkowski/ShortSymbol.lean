module

public import ChristoffelMinkowski.ShortCauchy
public import TauCeti.Analysis.Holder.Algebra
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Extending the angular symbol

Near the origin the identity replaces the principal matrix. On every
sphere of radius at least one, the radial eigenvalue equals one. Clamping
the radius keeps the coefficients bounded at infinity.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Continuation TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T : ℝ} {n : ℕ} {l M : ℝ}

structure Symbol (α : ℝ≥0) (l M : ℝ) (A : Directions n → Array n) : Prop where
  lower : ∀ (x : Directions n) (ξ : Ambient n),
    l * (‖ξ‖^2 - ⟪x.val,ξ⟫^2) ≤ (Matrix.of (A x)).toQuadraticForm' ξ
  bound : ∀ x i j, |A x i j| ≤ M
  holder : ∀ x y i j, |A x i j - A y i j| ≤ M * dist x y ^ (α:ℝ)

def radius (y : Ambient n) := min (max ‖y‖ 1) 2

theorem radius_mem (y : Ambient n) : radius y ∈ Icc (1:ℝ) 2 :=
  ⟨le_min (le_max_right _ _) (by norm_num),min_le_right _ _⟩

theorem radius_eq (x : Directions n) {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) :
    radius (r • x.val) = r := by
  rw [radius,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans_le hr.1),max_eq_left hr.1,min_eq_left hr.2]

theorem radius_lip (x y : Ambient n) : |radius x - radius y| ≤ dist x y := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((abs_max_sub_max_le_abs _ _ _).trans (by
    rw [dist_eq_norm]; exact abs_norm_sub_norm_le _ _)) (by simp)

theorem radius_holder (n : ℕ) (T : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ R : Euclidean n α T, (∀ p, R p = radius p.val.space) ∧ ‖R‖ ≤ 3 := by
  rw [show (3:ℝ) = 2 + 1 from by norm_num]
  apply holder_of_bounds hα (fun p : Cyl (Ambient n) T => radius p.val.space)
    (by norm_num) (by norm_num)
  · intro p
    have h := radius_mem p.val.space
    rw [Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le h.1)]
    exact h.2
  · intro p q
    rw [Real.dist_eq]
    refine power_bound hα₁ zero_le_one dist_nonneg ?_ ?_
    · have hp := radius_mem p.val.space
      have hq := radius_mem q.val.space
      exact abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
    · rw [one_mul]; exact (radius_lip _ _).trans (dist_space_le _ _)

theorem complement_holder (n : ℕ) (T : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ R : Euclidean n α T, (∀ p, R p = 1 - cut p.val.space) ∧ ‖R‖ ≤ 3 := by
  rw [show (3:ℝ) = 1 + 2 from by norm_num]
  apply holder_of_bounds hα (fun p : Cyl (Ambient n) T => 1 - cut p.val.space)
    zero_le_one (by norm_num)
  · intro p
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cut_le _))]
    exact sub_le_self _ (cut_nonneg _)
  · intro p q
    rw [Real.dist_eq,sub_sub_sub_cancel_left,abs_sub_comm]
    exact cut_holder hα₁ _ _

theorem coordinate_holder (n : ℕ) (T : ℝ) (hα : 0 < α) (hα₁ : α ≤ 1) (i : Ind n) :
    ∃ X : Round n α T, (∀ p, X p = p.val.space.val i) ∧ ‖X‖ ≤ 3 := by
  rw [show (3:ℝ) = 1 + 2 from by norm_num]
  apply holder_of_bounds hα (fun p : Cyl (Directions n) T => p.val.space.val i)
    zero_le_one (by norm_num)
  · intro p
    exact (PiLp.norm_apply_le _ _).trans_eq (norm_eq_of_mem_sphere _)
  · intro p q
    have he := PiLp.dist_apply_le p.val.space.val q.val.space.val i
    have hd : dist p.val.space.val q.val.space.val ≤ dist p q := dist_space_le p q
    refine power_bound hα₁ (by norm_num) dist_nonneg ?_ (he.trans (hd.trans (by
      linarith [dist_nonneg (x := p) (y := q)])))
    exact he.trans ((dist_le_norm_add_norm _ _).trans (by simp; norm_num))

variable {A : Directions n → Array n}

theorem Symbol.coefficient (h : Symbol α l M A) (T : ℝ) (hα : 0 < α)
    (hM : 0 ≤ M) (i j : Ind n) :
    ∃ D : Round n α T, (∀ p, D p = A p.val.space i j) ∧ ‖D‖ ≤ M + M := by
  apply holder_of_bounds hα (fun p : Cyl (Directions n) T => A p.val.space i j) hM hM
  · intro p
    rw [Real.norm_eq_abs]
    exact h.bound _ _ _
  · intro p q
    rw [Real.dist_eq]
    exact (h.holder _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_space_le p q) α.2) hM)


abbrev delta (n : ℕ) := (1 : Matrix (Ind n) (Ind n) ℝ)

def principal (A : Directions n → Array n) (y : Ambient n) (i j : Ind n) :=
  let x := directionOf y
  (1 - cut y) * delta n i j + radius y ^ 2 * (cut y * A x i j) +
    cut y * (x.val i * x.val j)

theorem principal_ray (A : Directions n → Array n) (x : Directions n)
    {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) (i j : Ind n) :
    principal A (r • x.val) i j = r ^ 2 * A x i j + x.val i * x.val j := by
  have hp := zero_lt_one.trans_le hr.1
  have hc : 1 ≤ ‖r • x.val‖ := by
    rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_of_pos hp]; exact hr.1
  simp only [principal,cut_eq hc,radius_eq x hr,directionOf_pos_smul hp,sub_self,
    zero_mul,zero_add,one_mul]

theorem rank_form (x ξ : Ambient n) :
    (Matrix.of fun i j => x i * x j).toQuadraticForm' ξ = ⟪x,ξ⟫^2 := by
  rw [Matrix.toQuadraticForm'_apply_eq_sum_sum,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.of_apply,dotProduct,Pi.star_apply,star_trivial,sq,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem principal_form (A : Directions n → Array n) (y ξ : Ambient n) :
    (Matrix.of (principal A y)).toQuadraticForm' ξ =
      (1 - cut y) * ‖ξ‖ ^ 2 + cut y *
        (radius y ^ 2 * (Matrix.of (A (directionOf y))).toQuadraticForm' ξ +
          ⟪(directionOf y).val,ξ⟫ ^ 2) := by
  rw [← rank_form,← PDE.toQuadraticForm'_one ξ]
  simp only [Matrix.toQuadraticForm'_apply_eq_sum_sum,Matrix.of_apply,principal,delta,
    Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Symbol.lower_radius (h : Symbol α l M A) (hl : 0 ≤ l)
    (x : Directions n) (ξ : Ambient n) {r : ℝ} (hr : 1 ≤ r) :
    min l 1 * ‖ξ‖^2 ≤ r^2 * (Matrix.of (A x)).toQuadraticForm' ξ + ⟪x.val,ξ⟫^2 := by
  have hi := abs_real_inner_le_norm x.val ξ
  rw [norm_eq_of_mem_sphere,one_mul] at hi
  have hi' : 0 ≤ ‖ξ‖^2 - ⟪x.val,ξ⟫^2 := sub_nonneg.mpr (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2)
  have h₁ := (mul_le_mul_of_nonneg_right (min_le_left l 1) hi').trans (h.lower x ξ)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right l 1) (sq_nonneg ⟪x.val,ξ⟫)
  have h₃ := le_mul_of_one_le_left ((mul_nonneg hl hi').trans (h.lower x ξ))
    (one_le_pow₀ (n := 2) hr)
  linarith

theorem Symbol.lower_principal (h : Symbol α l M A) (hl : 0 ≤ l) (y ξ : Ambient n) :
    min l 1 * ‖ξ‖^2 ≤ (Matrix.of (principal A y)).toQuadraticForm' ξ := by
  rw [principal_form]
  have h₁ := mul_le_mul_of_nonneg_left (h.lower_radius hl (directionOf y) ξ (radius_mem y).1)
    (cut_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg ‖ξ‖) (min_le_right l 1))
    (sub_nonneg.mpr (cut_le y))
  linarith

end ChristoffelMinkowski.Short

