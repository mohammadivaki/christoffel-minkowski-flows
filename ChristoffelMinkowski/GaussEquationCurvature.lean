module

public import ChristoffelMinkowski.GaussEquationConnection
public import ChristoffelMinkowski.PrincipalBasis
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Abel

/-!
# The Gauss equation in Section 2

We compute the commutator of two projected derivatives. The second Euclidean
derivatives cancel by symmetry. Differentiating the projection produces
the two terms of the Gauss equation. For commuting fields the bracket
vanishes, as in the coordinate formula on p. 2378.
-/

@[expose] public section
noncomputable section

open Filter Topology VectorField
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.UnitGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N X Y Z : E → E} {x v w : E}

/-- The curvature of the projected connection, with the sign convention of Section 2. -/
def curvature (N X Y Z : E → E) (x : E) :=
  covDeriv N X (covDeriv N Y Z) x - covDeriv N Y (covDeriv N X Z) x -
    covDeriv N (lieBracket ℝ X Y) Z x

theorem covDeriv_iterate (hN : UnitGradient N x) (X : E → E)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (htY : ⟪N x,Y x⟫ = 0) (htZ : TangentExtension N Z x) :
    covDeriv N X (covDeriv N Y Z) x =
      project N x (fderiv ℝ Z x (fderiv ℝ Y x (X x)) +
        fderiv ℝ (fderiv ℝ Z) x (X x) (Y x)) +
      form N x (Y x) (Z x) • fderiv ℝ N x (X x) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ Z) x := hZ.fderiv_right (by norm_num)
  have he := hd.differentiableAt one_ne_zero
  have hp := hN.derivative_project (he.clm_apply hY) (X x)
  rw [hN.normal_component (hZ.differentiableAt (by norm_num)) htZ htY, neg_smul,
    sub_neg_eq_add, fderiv_clm_apply he hY] at hp
  exact hp

/-- The vector form, with no restriction on the bracket of the first two fields. -/
theorem gauss_curvature (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (htX : ⟪N x,X x⟫ = 0) (htY : ⟪N x,Y x⟫ = 0) (htZ : TangentExtension N Z x) :
    curvature N X Y Z x =
      form N x (Y x) (Z x) • fderiv ℝ N x (X x) -
      form N x (X x) (Z x) • fderiv ℝ N x (Y x) := by
  rw [curvature, hN.covDeriv_iterate X hY hZ htY htZ, hN.covDeriv_iterate Y hX hZ htX htZ,
    hZ.isSymmSndFDerivAt (by simp) (Y x) (X x), covDeriv, lieBracket]
  simp only [map_add, map_sub]
  abel

theorem gauss_curvature_inner (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (htX : ⟪N x,X x⟫ = 0) (htY : ⟪N x,Y x⟫ = 0) (htZ : TangentExtension N Z x) (w : E) :
    ⟪curvature N X Y Z x,w⟫ =
      form N x (X x) w * form N x (Y x) (Z x) -
      form N x (X x) (Z x) * form N x (Y x) w := by
  rw [hN.gauss_curvature hX hY hZ htX htY htZ, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, mul_comm (form N x (Y x) (Z x))]
  rfl

theorem curvature_of_commute (N Z : E → E) (hc : lieBracket ℝ X Y x = 0) :
    curvature N X Y Z x =
    covDeriv N X (covDeriv N Y Z) x - covDeriv N Y (covDeriv N X Z) x := by
  simp only [curvature, covDeriv, hc, map_zero, sub_zero]

/-- The uncontracted Gauss equation for commuting fields. -/
theorem gauss_commutator (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (htX : ⟪N x,X x⟫ = 0) (htY : ⟪N x,Y x⟫ = 0) (htZ : TangentExtension N Z x)
    (hc : lieBracket ℝ X Y x = 0) :
    covDeriv N X (covDeriv N Y Z) x - covDeriv N Y (covDeriv N X Z) x =
      form N x (Y x) (Z x) • fderiv ℝ N x (X x) -
      form N x (X x) (Z x) • fderiv ℝ N x (Y x) := by
  rw [← curvature_of_commute N Z hc, hN.gauss_curvature hX hY hZ htX htY htZ]

/-- The covariant Riemann tensor in the order of the four indices on p. 2378. -/
theorem gauss_commutator_inner (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (htX : ⟪N x,X x⟫ = 0) (htY : ⟪N x,Y x⟫ = 0) (htZ : TangentExtension N Z x)
    (hc : lieBracket ℝ X Y x = 0) (w : E) :
    ⟪covDeriv N X (covDeriv N Y Z) x - covDeriv N Y (covDeriv N X Z) x,w⟫ =
      form N x (X x) w * form N x (Y x) (Z x) -
      form N x (X x) (Z x) * form N x (Y x) w := by
  rw [← curvature_of_commute N Z hc, hN.gauss_curvature_inner hX hY hZ htX htY htZ]

/-- Extend a tangent vector by projecting the corresponding constant field. -/
def tangentField (N : E → E) (v : E) (z : E) := project N z v

theorem tangentField_smooth {m : ℕ∞ω} (hs : ContDiffAt ℝ m N x) (v : E) :
    ContDiffAt ℝ m (tangentField N v) x :=
  contDiffAt_const.sub ((hs.inner ℝ contDiffAt_const).smul hs)

theorem tangentField_tangent (hN : UnitGradient N x) (v : E) :
    TangentExtension N (tangentField N v) x :=
  tangentExtension_of_near (hN.near.mono fun _ hz => hz.project_tangent v)

theorem tangentField_value (hv : ⟪N x,v⟫ = 0) : tangentField N v x = v :=
  project_eq_self hv

theorem tangentField_parallel (hN : UnitGradient N x) (hv : ⟪N x,v⟫ = 0) (X : E → E) :
    covDeriv N X (tangentField N v) x = 0 := by
  have he := hN.derivative_project (Y := Function.const E v) (differentiableAt_const v) (X x)
  rw [fderiv_const, Function.const_apply, hv, zero_smul, sub_zero] at he
  exact he.trans (map_zero (project N x))

/-- The projected constant extensions commute at the base point. -/
theorem tangentField_commute (hN : UnitGradient N x)
    (hv : ⟪N x,v⟫ = 0) (hw : ⟪N x,w⟫ = 0) :
    lieBracket ℝ (tangentField N v) (tangentField N w) x = 0 := by
  rw [← hN.torsion_free ((tangentField_smooth hN.smooth v).differentiableAt (by norm_num))
      ((tangentField_smooth hN.smooth w).differentiableAt (by norm_num))
      (hN.tangentField_tangent v) (hN.tangentField_tangent w),
    hN.tangentField_parallel hv, hN.tangentField_parallel hw, sub_self]

/-- The curvature is independent of the chosen tangent extensions. -/
theorem curvature_eq_tangentField (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (hZ : ContDiffAt ℝ 2 Z x)
    (htX : ⟪N x,X x⟫ = 0) (htY : ⟪N x,Y x⟫ = 0) (htZ : TangentExtension N Z x) :
    curvature N X Y Z x = curvature N (tangentField N (X x))
      (tangentField N (Y x)) (tangentField N (Z x)) x := by
  have hd (v : E) : ContDiffAt ℝ 2 (tangentField N v) x :=
    (tangentField_smooth hN.smooth v).of_le (by norm_num)
  rw [hN.gauss_curvature hX hY hZ htX htY htZ,
    hN.gauss_curvature ((hd _).differentiableAt (by norm_num))
      ((hd _).differentiableAt (by norm_num)) (hd _) (hN.tangentField_tangent _).tangent
      (hN.tangentField_tangent _).tangent (hN.tangentField_tangent _),
    tangentField_value htX, tangentField_value htY, tangentField_value htZ.tangent]

end ChristoffelMinkowski.Spherical.UnitGradient
