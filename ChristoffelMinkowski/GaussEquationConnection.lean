module

public import ChristoffelMinkowski.SignedGeometry
public import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The induced connection and Gauss formula in Section 2

We represent tangent fields by ambient extensions. The covariant derivative
is the tangential projection of the Euclidean derivative. We prove metric
compatibility, the Gauss formula with the exterior normal, and the vanishing
of the torsion. For a signed distance tube we verify the tangency condition
below by differentiating along the hypersurface in `GaussEquation`.
-/

@[expose] public section
noncomputable section

open Filter Topology VectorField
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.UnitGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N X Y Z : E → E} {x v : E}

/-- Orthogonal projection onto the hyperplane perpendicular to the unit normal. -/
def project (N : E → E) (x : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (innerSL ℝ (N x)).smulRight (N x)

theorem project_apply (N : E → E) (x v : E) :
    project N x v = v - ⟪N x,v⟫ • N x := rfl

theorem project_eq_self (hv : ⟪N x,v⟫ = 0) : project N x v = v := by
  rw [project_apply, hv, zero_smul, sub_zero]

theorem project_tangent (hN : UnitGradient N x) (v : E) :
    ⟪N x,project N x v⟫ = 0 := by
  rw [project_apply, inner_sub_right, real_inner_smul_right, hN.unit.self_of_nhds,
    mul_one, sub_self]

theorem project_normal (hN : UnitGradient N x) : project N x (N x) = 0 := by
  rw [project_apply, hN.unit.self_of_nhds, one_smul, sub_self]

theorem project_differential (hN : UnitGradient N x) (v : E) :
    project N x (fderiv ℝ N x v) = fderiv ℝ N x v :=
  project_eq_self ((real_inner_comm _ _).trans (hN.form_normal v))

/-- The Levi-Civita connection of the induced metric. -/
def covDeriv (N X Y : E → E) (x : E) : E :=
  project N x (fderiv ℝ Y x (X x))

theorem covDeriv_tangent (hN : UnitGradient N x) (X Y : E → E) :
    ⟪N x,covDeriv N X Y x⟫ = 0 := hN.project_tangent _

theorem covDeriv_add_left (N X Y Z : E → E) (x : E) :
    covDeriv N (X + Y) Z x = covDeriv N X Z x + covDeriv N Y Z x := by
  simp only [covDeriv, Pi.add_apply, map_add]

theorem covDeriv_smul_left (N X Y : E → E) (x : E) (a : E → ℝ) :
    covDeriv N (a • X) Y x = a x • covDeriv N X Y x := by
  change project N x (fderiv ℝ Y x (a x • X x)) = _
  rw [map_smul, map_smul]
  rfl

theorem covDeriv_add_right (N X : E → E) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) :
    covDeriv N X (Y + Z) x = covDeriv N X Y x + covDeriv N X Z x := by
  unfold covDeriv
  rw [fderiv_add hY hZ]
  exact map_add (project N x) _ _

theorem covDeriv_leibniz (X : E → E) {a : E → ℝ} (ha : DifferentiableAt ℝ a x)
    (hY : DifferentiableAt ℝ Y x) (ht : ⟪N x,Y x⟫ = 0) :
    covDeriv N X (a • Y) x =
      a x • covDeriv N X Y x + fderiv ℝ a x (X x) • Y x := by
  unfold covDeriv
  rw [fderiv_smul ha hY]
  change project N x (a x • fderiv ℝ Y x (X x) + fderiv ℝ a x (X x) • Y x) = _
  rw [map_add, map_smul, map_smul, project_eq_self ht]

theorem metric_compatible (X : E → E) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (htY : ⟪N x,Y x⟫ = 0) (htZ : ⟪N x,Z x⟫ = 0) :
    fderiv ℝ (fun z => ⟪Y z,Z z⟫) x (X x) =
      ⟪covDeriv N X Y x,Z x⟫ + ⟪Y x,covDeriv N X Z x⟫ := by
  rw [fderiv_inner_apply ℝ hY hZ, add_comm, covDeriv, covDeriv, project_apply,
    project_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (N x) (Y x), htY, htZ, mul_zero,
    mul_zero, sub_zero, sub_zero]

/-- At the point in question the field is tangent and the tangential
derivatives of its normal component vanish. -/
structure TangentExtension (N Y : E → E) (x : E) : Prop where
  tangent : ⟪N x,Y x⟫ = 0
  derivative : ∀ v, ⟪N x,v⟫ = 0 → fderiv ℝ (fun z => ⟪N z,Y z⟫) x v = 0

theorem tangentExtension_of_near (ht : ∀ᶠ z in 𝓝 x, ⟪N z,Y z⟫ = 0) :
    TangentExtension N Y x := by
  have he : (fun z => ⟪N z,Y z⟫) =ᶠ[𝓝 x] Function.const E (0 : ℝ) := ht
  refine ⟨ht.self_of_nhds, fun v _ => ?_⟩
  rw [he.fderiv_eq, fderiv_const]
  rfl

theorem normal_component (hN : UnitGradient N x) (hY : DifferentiableAt ℝ Y x)
    (ht : TangentExtension N Y x) (hv : ⟪N x,v⟫ = 0) :
    ⟪N x,fderiv ℝ Y x v⟫ = -form N x v (Y x) := by
  have hd := ht.derivative v hv
  rw [fderiv_inner_apply ℝ (hN.smooth.differentiableAt (by norm_num)) hY] at hd
  exact add_eq_zero_iff_eq_neg.mp hd

/-- The Gauss formula in the order of the arguments on p. 2377. -/
theorem gauss_formula (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (htX : TangentExtension N X x) (htY : ⟪N x,Y x⟫ = 0) :
    fderiv ℝ X x (Y x) = covDeriv N Y X x - form N x (X x) (Y x) • N x := by
  have hs : form N x (Y x) (X x) = form N x (X x) (Y x) :=
    hN.symmetric.self_of_nhds _ _
  rw [covDeriv, project_apply, hN.normal_component hX htX htY, hs, neg_smul,
    sub_neg_eq_add, add_sub_cancel_right]

theorem torsion_free (hN : UnitGradient N x) (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) (htX : TangentExtension N X x)
    (htY : TangentExtension N Y x) :
    covDeriv N X Y x - covDeriv N Y X x = lieBracket ℝ X Y x := by
  have hs : form N x (Y x) (X x) = form N x (X x) (Y x) :=
    hN.symmetric.self_of_nhds _ _
  rw [lieBracket, hN.gauss_formula hY htY htX.tangent, hN.gauss_formula hX htX htY.tangent,
    hs, sub_sub_sub_cancel_right]

/-- Differentiate the projected field and project once more. -/
theorem derivative_project (hN : UnitGradient N x) (hY : DifferentiableAt ℝ Y x) (v : E) :
    project N x (fderiv ℝ (fun z => project N z (Y z)) x v) =
      project N x (fderiv ℝ Y x v) - ⟪N x,Y x⟫ • fderiv ℝ N x v := by
  let a := fun z => ⟪N z,Y z⟫
  have hd := hN.smooth.differentiableAt (by norm_num)
  have ha : DifferentiableAt ℝ a x := hd.inner ℝ hY
  change project N x (fderiv ℝ (Y - a • N) x v) = _
  rw [fderiv_sub hY (ha.smul hd), fderiv_smul ha hd]
  change project N x (fderiv ℝ Y x v -
    (a x • fderiv ℝ N x v + fderiv ℝ a x v • N x)) = _
  rw [map_sub, map_add, map_smul, map_smul, hN.project_normal, smul_zero, add_zero,
    hN.project_differential]

end ChristoffelMinkowski.Spherical.UnitGradient
