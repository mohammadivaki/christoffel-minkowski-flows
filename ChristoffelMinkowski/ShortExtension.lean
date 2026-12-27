module

public import ChristoffelMinkowski.ShortHolder
public import ChristoffelMinkowski.RadialProjection
import Mathlib.Tactic.Linarith

/-!
# Extending the forcing from the sphere to the annulus

A cutoff removes the singularity at the origin. Its transition lies in the
ball of radius one, where the auxiliary equation need not agree with the
support equation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Continuation TauCeti TauCeti.ParabolicSpaceTime

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {T : ℝ} {n : ℕ}

theorem dist_space_le (p q : Cyl X T) : dist p.val.space q.val.space ≤ dist p q := by
  rw [slab_dist]
  exact le_add_of_nonneg_right (Real.sqrt_nonneg _)

theorem power_bound (hα : α ≤ 1) {C r d : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hr : r ≤ C) (hl : r ≤ C * d) : r ≤ C * d ^ (α:ℝ) := by
  rcases le_or_gt 1 d with h|h
  · exact hr.trans (le_mul_of_one_le_right hC (Real.one_le_rpow h α.2))
  rcases hd.eq_or_lt with he|hpos
  · rw [← he,mul_zero] at hl
    exact hl.trans (by positivity)
  have he : (α:ℝ) ≤ 1 := by exact_mod_cast hα
  exact hl.trans (mul_le_mul_of_nonneg_left (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos h.le he) hC)

def cut (x : Ambient n) := min (max (2 * ‖x‖ - 1) 0) 1

theorem cut_nonneg (x : Ambient n) : 0 ≤ cut x :=
  le_min (le_max_right _ _) zero_le_one

theorem cut_le (x : Ambient n) : cut x ≤ 1 := min_le_right _ _

theorem cut_eq {x : Ambient n} (hx : 1 ≤ ‖x‖) : cut x = 1 :=
  min_eq_right ((show 1 ≤ 2 * ‖x‖ - 1 by linarith).trans (le_max_left _ _))

theorem cut_lip (x y : Ambient n) : |cut x - cut y| ≤ 2 * dist x y := by
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  refine max_le ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by simp)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by norm_num)

theorem cut_holder (hα : α ≤ 1) (p q : Cyl (Ambient n) T) :
    |cut p.val.space - cut q.val.space| ≤ 2 * dist p q ^ (α:ℝ) := by
  apply power_bound hα (by norm_num) dist_nonneg _ ((cut_lip _ _).trans
    (mul_le_mul_of_nonneg_left (dist_space_le _ _) (by norm_num)))
  exact abs_le.mpr ⟨by linarith [cut_le q.val.space,cut_nonneg p.val.space],
    by linarith [cut_le p.val.space,cut_nonneg q.val.space]⟩

theorem direction_lip (x y : Ambient n) (hy : cut y ≠ 0) :
    dist (directionOf x) (directionOf y) ≤ 4 * dist x y := by
  have hh : 1 ≤ 2 * ‖y‖ := by
    by_contra! h
    exact hy (by rw [cut,max_eq_right (by linarith),min_eq_left zero_le_one])
  have he : ‖y‖ * dist (directionOf x) (directionOf y) =
      dist (‖y‖ • (directionOf x).val) y := by
    calc
      _ = dist (‖y‖ • (directionOf x).val) (‖y‖ • (directionOf y).val) := by
        rw [dist_smul₀,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg y)]
        rfl
      _ = _ := by rw [norm_smul_directionOf]
  have hx : dist (‖y‖ • (directionOf x).val) x ≤ dist x y := by
    calc
      _ = dist (‖y‖ • (directionOf x).val) (‖x‖ • (directionOf x).val) := by
        rw [norm_smul_directionOf]
      _ = |‖y‖ - ‖x‖| := by
        rw [dist_eq_norm,← sub_smul,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs]
      _ ≤ dist x y := by rw [abs_sub_comm,dist_eq_norm]; exact abs_norm_sub_norm_le _ _
  have hb := dist_triangle (‖y‖ • (directionOf x).val) x y
  rw [← he] at hb
  linarith [mul_le_mul_of_nonneg_right hh (dist_nonneg (x := directionOf x)
    (y := directionOf y))]

def project (p : Cyl (Ambient n) T) : Cyl (Directions n) T :=
  slabMk (directionOf p.val.space) (slabTime p)

theorem project_lip (p q : Cyl (Ambient n) T) (hq : cut q.val.space ≠ 0) :
    dist (project p) (project q) ≤ 4 * dist p q := by
  rw [slab_dist,slab_dist p q]
  simp only [project,space_slabMk,time_slabMk,coe_slabTime]
  linarith [direction_lip p.val.space q.val.space hq, Real.sqrt_nonneg |p.val.time - q.val.time|]

def extension (f : Round n α T) (p : Cyl (Ambient n) T) :=
  cut p.val.space * f (project p)

theorem extension_ray (f : Round n α T) (p : Cyl (Directions n) T)
    {r : ℝ} (hr : 1 ≤ r) : extension f (ray p r) = f p := by
  have hp := zero_lt_one.trans_le hr
  have hd : 1 ≤ ‖r • p.val.space.val‖ := by
    rw [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_of_pos hp]
    exact hr
  simp only [extension,project,ray,space_slabMk,cut_eq hd,directionOf_pos_smul hp,
    slabTime_slabMk,slabMk_space_slabTime,one_mul]


theorem extension_bound (hα : 0 < α) (hα₁ : α ≤ 1) (f : Round n α T) :
    ∃ g : Euclidean n α T, (∀ p, g p = extension f p) ∧
      ‖g‖ ≤ (1 + (2 + 4 ^ (α:ℝ))) * ‖f‖ := by
  rw [add_mul,one_mul]
  apply holder_of_bounds hα (extension f) (norm_nonneg _) (by positivity)
  · intro p
    rw [extension,Real.norm_eq_abs,abs_mul,abs_of_nonneg (cut_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cut_le _)).trans (f.abs_apply_le_norm _)
  · intro p q
    have h₁ := mul_le_mul (cut_holder hα₁ p q) (f.abs_apply_le_norm (project p))
      (abs_nonneg _) (by positivity)
    have h₂ : |cut q.val.space * (f (project p) - f (project q))| ≤
        ‖f‖ * (4 ^ (α:ℝ) * dist p q ^ (α:ℝ)) := by
      by_cases hq : cut q.val.space = 0
      · rw [hq,zero_mul,abs_zero]; positivity
      have h := Real.rpow_le_rpow dist_nonneg (project_lip p q hq) α.2
      rw [Real.mul_rpow (by norm_num) dist_nonneg] at h
      rw [abs_mul,abs_of_nonneg (cut_nonneg _),← Real.dist_eq]
      exact (mul_le_of_le_one_left dist_nonneg (cut_le _)).trans
        ((hdist f _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    rw [Real.dist_eq, show extension f p - extension f q =
      (cut p.val.space - cut q.val.space) * f (project p) +
      cut q.val.space * (f (project p) - f (project q)) from by unfold extension; ring]
    rw [← abs_mul] at h₁
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring!))

theorem extension_operator (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∃ L : Round n α T →L[ℝ] Euclidean n α T,
      ‖L‖ ≤ K ∧ ∀ f p, L f p = extension f p := by
  refine ⟨1 + (2 + 4 ^ (α:ℝ)),by positivity,fun T =>
    holder_operator (by positivity) extension (extension_bound hα hα₁) ?_ ?_⟩
  · intro f g p
    rw [extension,extension,extension,HolderSpace.add_apply,mul_add]
  · intro c f p
    rw [extension,extension,HolderSpace.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

end ChristoffelMinkowski.Short

