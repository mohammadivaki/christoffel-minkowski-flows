module

public import ChristoffelMinkowski.RadialGauss
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# A smooth local family of rotations on the sphere

The composition of two hyperplane reflections takes a fixed unit
vector to a nearby direction. Both the rotation and its inverse are
smooth at the fixed direction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation Submodule


variable {n : ℕ}

theorem smooth_reflection_family {f : Ambient n → Ambient n} {x : Ambient n}
    (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y =>
      (ℝ ∙ f y)ᗮ.reflection.toContinuousLinearEquiv.toContinuousLinearMap) x := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro v
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun y => (ℝ ∙ f y)ᗮ.reflection v) x
  simp only [reflection_orthogonal_apply,reflection_singleton_apply,RCLike.ofReal_real_eq_id,
    id_eq,two_smul]
  have hn := (contDiffAt_norm ℝ h).comp x hf
  have ha := ((hf.inner ℝ (contDiffAt_const (c := v))).div (hn.pow 2)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr h))).smul hf
  exact ((ha.add ha).sub contDiffAt_const).neg

theorem local_rotations (x : Directions n) :
    ∃ Q : Ambient n → (Ambient n ≃ₗᵢ[ℝ] Ambient n), Q x.val = 1 ∧
      ContDiffAt ℝ ∞ (fun y => (Q y).toContinuousLinearEquiv.toContinuousLinearMap) x.val ∧
      ContDiffAt ℝ ∞ (fun y => (Q y).symm.toContinuousLinearEquiv.toContinuousLinearMap) x.val ∧
      ∀ᶠ y in 𝓝 x.val, Q y x.val = ‖y‖⁻¹ • y := by
  let R := fun y : Ambient n => (ℝ ∙ (x.val + unit y))ᗮ.reflection
  let L := fun y => (R y).toContinuousLinearEquiv.toContinuousLinearMap
  have hx : x.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : unit x.val = x.val := by simp [unit]
  have hn : x.val + unit x.val ≠ 0 := by
    rw [he,← two_smul ℝ]
    exact smul_ne_zero two_ne_zero hx
  have hc : ContDiffAt ℝ ∞ L x.val :=
    smooth_reflection_family (contDiffAt_const.add (unit_smooth hx)) hn
  refine ⟨fun y => R y * R x.val,?_,?_,?_,?_⟩
  · exact reflection_mul_reflection _
  · apply (hc.clm_comp (contDiffAt_const (c := L x.val))).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => rfl
  · apply ((contDiffAt_const (c := L x.val)).clm_comp hc).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => ContinuousLinearMap.ext fun v => rfl
  have hr (y : Ambient n) (hy : y ≠ 0) : R y x.val = -(unit y) := by
    have hu : ‖unit y‖ = 1 := by simpa using unit_mem hy
    simpa [R] using reflection_sub (v := x.val) (w := -unit y) (by simp [hu])
  filter_upwards [eventually_ne_nhds hx] with y hy
  change R y (R x.val x.val) = unit y
  rw [hr x.val hx,he,map_neg,hr y hy,neg_neg]

end ChristoffelMinkowski.LabelFlow
