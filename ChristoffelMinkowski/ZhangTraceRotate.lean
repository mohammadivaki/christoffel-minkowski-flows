module

public import ChristoffelMinkowski.ZhangBasic
public import ChristoffelMinkowski.SphereRotations
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Transport of the spherical averages

For two unit vectors u and v, reflections in the hyperplanes orthogonal
to u and to the bisector of u and v give an isometry taking u to v.
Its displacement on the unit sphere is at most four times the chord
length. This estimate suffices to control the Hölder seminorm uniformly
in the degree of the averaging polynomial.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Zhang.Trace

open Spherical
variable {n : ℕ}

private def mirror (x : Ambient n) := (ℝ ∙ x)ᗮ.reflection

private theorem mirror_apply (u : Directions n) (x : Ambient n) :
    mirror u.val x = x - (2 : ℝ) • (⟪u.val,x⟫ • u.val) := by
  simp [mirror,reflection_orthogonal_apply,reflection_singleton_apply,two_smul]

private theorem mirror_diff (u v w : Directions n) :
    ‖mirror u.val w.val - mirror v.val w.val‖ ≤ 4 * ‖u.val - v.val‖ := by
  have ha : |⟪u.val,w.val⟫| ≤ 1 := by simpa using abs_real_inner_le_norm u.val w.val
  have hb : |⟪u.val - v.val,w.val⟫| ≤ ‖u.val - v.val‖ := by
    simpa using abs_real_inner_le_norm (u.val - v.val) w.val
  have he : mirror u.val w.val - mirror v.val w.val =
      -(2 : ℝ) • (⟪u.val,w.val⟫ • (u.val - v.val) + ⟪u.val - v.val,w.val⟫ • v.val) := by
    rw [mirror_apply,mirror_apply,inner_sub_left]
    module
  rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos zero_lt_two]
  calc
    _ ≤ 2 * (‖⟪u.val,w.val⟫ • (u.val - v.val)‖ + ‖⟪u.val - v.val,w.val⟫ • v.val‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two
    _ ≤ 2 * (‖u.val - v.val‖ + ‖u.val - v.val‖) := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_of_le_one_left (norm_nonneg _) ha) hb) zero_le_two
    _ = _ := by ring

private theorem bisector (u v : Directions n) (h : u.val + v.val ≠ 0) :
    ∃ b : Directions n, mirror b.val u.val = -v.val ∧ ‖b.val - u.val‖ ≤ ‖u.val - v.val‖ := by
  let x := u.val + v.val
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  let b : Directions n := ⟨‖x‖⁻¹ • x, by simp [norm_smul,hx]⟩
  have he : ‖x‖ • b.val = x := smul_inv_smul₀ hx _
  refine ⟨b,?_,?_⟩
  · have hh : (ℝ ∙ b.val) = ℝ ∙ (u.val - -v.val) := by
      rw [sub_neg_eq_add]
      exact span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hx)) x
    have hr := congrArg (fun K : Submodule ℝ (Ambient n) => Kᗮ.reflection u.val) hh
    exact hr.trans (reflection_sub (by simp))
  have h₁ : (2 : ℝ) • u.val - x = u.val - v.val := by
    unfold x
    module
  have h₂ : |2 - ‖x‖| ≤ ‖u.val - v.val‖ := by
    simpa [h₁,norm_smul] using abs_norm_sub_norm_le ((2 : ℝ) • u.val) x
  have h₃ : ‖(2 : ℝ) • b.val - x‖ ≤ ‖u.val - v.val‖ := by
    have h' : (2 : ℝ) • b.val - x = (2 - ‖x‖) • b.val := by rw [sub_smul,he]
    rw [h',norm_smul,Real.norm_eq_abs,norm_eq_of_mem_sphere,mul_one]
    exact h₂
  have h₄ := norm_sub_le ((2 : ℝ) • b.val - x) ((2 : ℝ) • u.val - x)
  rw [sub_sub_sub_cancel_right,h₁,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two] at h₄
  linarith

/-- An isometry with displacement bounded by a fixed multiple of the
distance between the two prescribed unit vectors. -/
theorem rotation (u v : Directions n) :
    ∃ R : Ambient n ≃ₗᵢ[ℝ] Ambient n, R u.val = v.val ∧
      ∀ w : Directions n, ‖w.val - R w.val‖ ≤ 4 * ‖u.val - v.val‖ := by
  by_cases h : u.val + v.val = 0
  · have hv : -u.val = v.val := neg_eq_of_add_eq_zero_right h
    refine ⟨LinearIsometryEquiv.neg ℝ,hv,fun w => ?_⟩
    change ‖w.val - -w.val‖ ≤ _
    rw [← hv,sub_neg_eq_add,sub_neg_eq_add,← two_smul ℝ,← two_smul ℝ]
    norm_num [norm_smul]
  obtain ⟨b,hb,hle⟩ := bisector u v h
  refine ⟨(mirror u.val).trans (mirror b.val),?_,fun w => ?_⟩
  · change mirror b.val (mirror u.val u.val) = v.val
    have he : mirror u.val u.val = -u.val := by
      simp [mirror_apply,two_smul]
    rw [he,map_neg,hb,neg_neg]
  · change ‖w.val - mirror b.val (mirror u.val w.val)‖ ≤ _
    rw [← (mirror b.val).norm_map (w.val - _),map_sub]
    have hi : mirror b.val (mirror b.val (mirror u.val w.val)) = mirror u.val w.val :=
      reflection_reflection _ _
    rw [hi]
    exact (mirror_diff b u w).trans (mul_le_mul_of_nonneg_left hle (by norm_num))

end ChristoffelMinkowski.Zhang.Trace
