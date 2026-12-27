module

public import ChristoffelMinkowski.GuanMaTrace
import Mathlib.Tactic.Ring

/-!
# The support Hessian in a parallel frame

Along a great circle in direction j we differentiate the entries of
the support Hessian. The normal components of the frame derivatives
account for the connection terms in its covariant derivative.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa.Parallel

open Spherical Newton Homotopy

variable {n : ℕ} (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (j i p : Fin n)

def entry (t : ℝ) :=
  form B.s (point B u j t).val (vector B u j i t) (vector B u j p t)

theorem entry_zero : entry B u j i p 0 = diag (B.radii u) i p := by
  rw [entry, point_zero, vector_zero, vector_zero, ← path_zero B u j]
  simp only [path, zero_smul, add_zero, move_zero]

theorem entry_smooth : ContDiffAt ℝ ∞ (entry B u j i p) 0 := by
  have hc : ContDiffAt ℝ ∞ (fun t => (point B u j t).val) 0 := by
    simp only [point, circle]
    fun_prop
  have hv (a) : ContDiffAt ℝ ∞ (vector B u j a) 0 := by
    unfold vector
    by_cases h : a = j <;> simp only [h, ↓reduceIte] <;> fun_prop
  have h := B.smooth (point B u j 0)
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  exact (((he.comp (f := fun t => (point B u j t).val) 0 hc).clm_apply (hv p)).clm_apply (hv i)).add
    (((h.comp (f := fun t => (point B u j t).val) 0 hc).sub
      ((hd.comp (f := fun t => (point B u j t).val) 0 hc).clm_apply hc)).mul ((hv i).inner ℝ (hv p)))

theorem point_deriv : HasDerivAt (fun t => (point B u j t).val) (direction B u j) 0 := by
  simpa only [point, circle, axis, sin_zero, cos_zero, neg_zero, zero_smul, one_smul,
    zero_add] using! (((Real.hasDerivAt_cos 0).smul_const u.val).add
      ((Real.hasDerivAt_sin 0).smul_const (direction B u j)))

theorem vector_deriv : HasDerivAt (vector B u j i)
    ((-⟪direction B u j, direction B u i⟫) • u.val) 0 := by
  by_cases h : i = j
  · subst i
    unfold vector
    simpa only [dot, ↓reduceIte, sin_zero, cos_zero, neg_zero, zero_smul, one_smul,
      add_zero] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const (direction B u j)))
  · unfold vector
    simpa only [dot, h, Ne.symm h, ↓reduceIte, neg_zero, zero_smul] using! hasDerivAt_const (0 : ℝ) (direction B u i)

set_option maxHeartbeats 1000000 in
theorem entry_deriv : HasDerivAt (entry B u j i p) (covariant B u j i p) 0 := by
  have h := B.smooth (point B u j 0)
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hc := point_deriv B u j
  have ha := vector_deriv B u j i
  have hb := vector_deriv B u j p
  have hQ := (((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply
    hb).clm_apply ha
  have hR := ((h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).sub
    (((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply hc)
  have hG := ha.inner ℝ hb
  refine (hQ.add (hR.mul hG)).congr_deriv ?_
  simp only [Function.comp_apply, vector_zero, point_zero, map_smul, smul_apply, smul_eq_mul,
    add_apply, real_inner_smul_left, real_inner_smul_right, normal, perpendicular, covariant, third]
  ring

end ChristoffelMinkowski.GuanMa.Parallel
