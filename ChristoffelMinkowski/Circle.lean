module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The support Hessian on great circles
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.Homotopy

lemma pos_near {X U : Type*} [TopologicalSpace X] [TopologicalSpace U]
    [CompactSpace U] {g : X → U → ℝ} {x : X} (hg : Continuous g.uncurry)
    (hp : ∀ u, 0 < g x u) : ∀ᶠ y in 𝓝 x, ∀ u, 0 < g y u := by
  simp only [← forall_mem_univ (p := fun u => 0 < g _ u)]
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro u _
  exact continuousAt_const.eventually_lt hg.continuousAt (hp u)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Support function after translation by −z. -/
@[expose] def gap (h : (sphere (0 : E) 1) → ℝ) (z : E) (u : (sphere (0 : E) 1)) : ℝ := h u - ⟪z, (u : E)⟫

variable {h : (sphere (0 : E) 1) → ℝ}

/-- Linear interpolation between the support functions of the unit ball
and the body with support function h. -/
@[expose] def interpolate (h : sphere (0 : E) 1 → ℝ) (τ : ℝ) (u : sphere (0 : E) 1) : ℝ :=
  1 - τ + τ * h u

omit [InnerProductSpace ℝ E] in
@[simp] theorem interpolate_one (h : sphere (0 : E) 1 → ℝ) : interpolate h 1 = h := by
  ext u
  simp [interpolate]

section Geometry

variable (u v : sphere (0 : E) 1) (ho : ⟪(u : E), (v : E)⟫ = 0)

/-- The unit speed great circle with initial point u and initial velocity v. -/
@[expose] def circle (t : ℝ) : sphere (0 : E) 1 :=
  ⟨Real.cos t • (u : E) + Real.sin t • (v : E), by
    rw [mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one]
    simp [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      ho, norm_eq_of_mem_sphere, Real.cos_sq_add_sin_sq]⟩

/-- The value of the spherical Hessian of h plus h times the round metric,
evaluated twice on the unit tangent v at u. -/
@[expose] def HasRadius (h : sphere (0 : E) 1 → ℝ) (r : ℝ) : Prop :=
  ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => h (circle u v ho s)) (d t) t) ∧
    HasDerivAt d (r - h u) 0

/-- On great circles the second derivative of a linear function is its negative.
The contribution from the translation cancels. -/
theorem radius_interpolate {r τ : ℝ} (z : E) (hr : HasRadius u v ho h r) :
    HasRadius u v ho (gap (interpolate h τ) z) (1 - τ + τ * r) := by
  obtain ⟨d, hd, hd'⟩ := hr
  let a := ⟪z, (u : E)⟫
  let b := ⟪z, (v : E)⟫
  refine ⟨fun s => τ * d s - (-Real.sin s * a + Real.cos s * b), ?_, ?_⟩
  · filter_upwards [hd] with t ht
    have H := ((ht.const_mul τ).const_add (1 - τ)).sub
      (((Real.hasDerivAt_cos t).mul_const a).add ((Real.hasDerivAt_sin t).mul_const b))
    simpa only [gap, interpolate, circle, inner_add_right, real_inner_smul_right, a, b] using! H
  · refine ((hd'.const_mul τ).sub (((Real.hasDerivAt_sin 0).neg.mul_const a).add
      ((Real.hasDerivAt_cos 0).mul_const b))).congr_deriv ?_
    simp only [gap, interpolate, a, Real.sin_zero, Real.cos_zero]
    ring

end Geometry

end ChristoffelMinkowski.Homotopy
