module

public import ChristoffelMinkowski.ShortMultiplier

/-!
# Primitives of the time dependent multiplier

The variation of the support function due to the global term is a
scalar primitive times a fixed smooth function. Its parabolic Hölder
norm gains a factor of order the square root of the length of the slab.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T A B : ℝ} {n : ℕ} {a b : ℝ → ℝ}

def primitive (a : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, a s

@[simp] theorem primitive_zero (a : ℝ → ℝ) : primitive a 0 = 0 :=
  intervalIntegral.integral_same

theorem primitive_rate (ha : Continuous a) (t : ℝ) :
    HasDerivAt (primitive a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
    (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt

theorem primitive_diff (ha : Continuous a) (hb : ∀ s, |a s| ≤ A) (s t : ℝ) :
    dist (primitive a t) (primitive a s) ≤ A * |t - s| := by
  rw [dist_eq_norm,primitive,primitive,← intervalIntegral.integral_add_adjacent_intervals
    (ha.intervalIntegrable 0 s) (ha.intervalIntegrable s t),add_sub_cancel_left]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
    (Real.norm_eq_abs _).trans_le (hb x)

theorem time_oscillation (hα₁ : α ≤ 1) (hT₁ : T ≤ 1)
    (p q : Cyl (Directions n) T) :
    |p.val.time - q.val.time| ≤ √T * dist p q ^ (α:ℝ) := by
  have hp : p.val.time ∈ Icc (0:ℝ) T := by
    simpa only [coe_slabTime] using (slabTime p).property
  have hq : q.val.time ∈ Icc (0:ℝ) T := by
    simpa only [coe_slabTime] using (slabTime q).property
  have h : |p.val.time - q.val.time| ≤ T := abs_le.mpr
    ⟨by linarith [hp.1,hq.2],by linarith [hq.1,hp.2]⟩
  let r := √|p.val.time - q.val.time|
  have hr : r ≤ √T := Real.sqrt_le_sqrt h
  have hr₁ : r ≤ 1 := hr.trans (by simpa using Real.sqrt_le_sqrt hT₁)
  have he : r ≤ r ^ (α:ℝ) := by
    rcases (Real.sqrt_nonneg |p.val.time - q.val.time|).eq_or_lt with h0|h0
    · exact (show 0 = r from h0).symm.trans_le (Real.rpow_nonneg h0.le _)
    simpa using Real.rpow_le_rpow_of_exponent_ge h0 hr₁ (show (α:ℝ) ≤ 1 by exact_mod_cast hα₁)
  have hd : r ≤ dist p q := by rw [slab_dist]; exact le_add_of_nonneg_left dist_nonneg
  exact (Real.mul_self_sqrt (abs_nonneg _)).symm.trans_le
    (mul_le_mul hr (he.trans (Real.rpow_le_rpow (Real.sqrt_nonneg _) hd α.coe_nonneg))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

def liftPrimitive (n : ℕ) (α : ℝ≥0) (T : ℝ) (a : ℝ → ℝ) : Round n α T :=
  _root_.Classical.epsilon fun g : Round n α T => ∀ p, g p = primitive a p.val.time

theorem liftPrimitive_spec (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) (hT : 0 < T)
    (hT₁ : T ≤ 1) (ha : Continuous a) (hA : 0 ≤ A) (hb : ∀ s, |a s| ≤ A) :
    (∀ p, liftPrimitive n α T a p = primitive a p.val.time) ∧
      ‖liftPrimitive n α T a‖ ≤ (T + √T) * A := by
  let f := fun p : Cyl (Directions n) T => primitive a p.val.time
  have hs (p) : ‖f p‖ ≤ T * A := by
    have hh := primitive_diff ha hb 0 p.val.time
    have hp : p.val.time ∈ Icc (0:ℝ) T := by
      simpa only [coe_slabTime] using (slabTime p).property
    rw [primitive_zero,dist_zero_right,sub_zero,abs_of_nonneg hp.1] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hp.2 hA).trans_eq (mul_comm _ _))
  have hl (p q) : dist (f p) (f q) ≤ √T * A * dist p q ^ (α:ℝ) := by
    rw [mul_comm _ A,mul_assoc]
    exact (primitive_diff ha hb _ _).trans
      (mul_le_mul_of_nonneg_left (time_oscillation hα₁ hT₁ p q) hA)
  obtain ⟨g,hg,hb'⟩ := holder_of_bounds hα f (by positivity) (by positivity) hs hl
  have hex : ∃ g : Round n α T, ∀ p, g p = primitive a p.val.time := ⟨g,hg⟩
  have hlift : ∀ p, liftPrimitive n α T a p = primitive a p.val.time :=
    _root_.Classical.epsilon_spec hex
  have he : liftPrimitive n α T a = g := by
    ext p
    exact (hlift p).trans (hg p).symm
  exact ⟨hlift,by rw [he,add_mul]; exact hb'⟩

theorem liftPrimitive_diff (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) (hT : 0 < T)
    (hT₁ : T ≤ 1) (ha : Continuous a) (hb : Continuous b) (hB : 0 ≤ B)
    (haB : ∀ s, |a s| ≤ B) (hbB : ∀ s, |b s| ≤ B) (hA : 0 ≤ A)
    (he : ∀ s, |a s - b s| ≤ A) :
    ‖liftPrimitive n α T a - liftPrimitive n α T b‖ ≤ (T + √T) * A := by
  obtain ⟨hl,hh⟩ := liftPrimitive_spec n hα hα₁ hT hT₁ (ha.sub hb) hA he
  have heq : liftPrimitive n α T a - liftPrimitive n α T b =
      liftPrimitive n α T (a - b) := by
    ext p
    rw [HolderSpace.sub_apply,hl,(liftPrimitive_spec _ hα hα₁ hT hT₁ ha hB haB).1,
      (liftPrimitive_spec _ hα hα₁ hT hT₁ hb hB hbB).1]
    exact (intervalIntegral.integral_sub (ha.intervalIntegrable _ _)
      (hb.intervalIntegrable _ _)).symm
  rw [heq]; exact hh

theorem time_field (n : ℕ) (hα : 0 < α) (hα₁ : α ≤ 1) (hT : 0 < T) (hT₁ : T ≤ 1) :
    ∃ V : Round n α T, (∀ p, V p = p.val.time) ∧ ‖V‖ ≤ T + √T := by
  obtain ⟨h,hb⟩ := liftPrimitive_spec n hα hα₁ hT hT₁ (a := fun _ => 1)
    continuous_const zero_le_one (fun _ => le_of_eq abs_one)
  refine ⟨_,fun p => (h p).trans ?_, by simpa using hb⟩
  simp [primitive,intervalIntegral.integral_const]

end ChristoffelMinkowski.Short

