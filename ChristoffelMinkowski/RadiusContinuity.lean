module

public import ChristoffelMinkowski.PrincipalLimit
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Continuity of the ordered principal radii

Reflection in the hyperplane perpendicular to u + v identifies the tangent
spaces at u and v. As v tends to u, this identification tends to the identity
on the tangent space at u. We compare the two support Hessians there, without
making a continuous choice of principal frames.
-/

public section
noncomputable section

open Set Metric Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.WeakLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ}

private def reflect (u v : Sphere E) : E ≃ₗᵢ[ℝ] E :=
  (ℝ ∙ (u.val + v.val))ᗮ.reflection

private lemma reflect_tangent (u v : Sphere E) (w : (ℝ ∙ u.val)ᗮ) :
    reflect u v w.val ∈ (ℝ ∙ v.val)ᗮ := by
  have he : reflect u v u.val = -v.val := by
    simpa [reflect] using reflection_sub (v := u.val) (w := -v.val) (by simp)
  have ho := (reflect u v).inner_map_map u.val w.val
  rw [he, inner_neg_left, mem_orthogonal_singleton_iff_inner_right.mp w.prop] at ho
  exact mem_orthogonal_singleton_iff_inner_right.mpr (neg_eq_zero.mp ho)

private lemma reflect_comm (u v : Sphere E) : reflect u v = reflect v u :=
  congrArg (fun z : E => (ℝ ∙ z)ᗮ.reflection) (add_comm u.val v.val)

private def move (u v : Sphere E) : (ℝ ∙ u.val)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ v.val)ᗮ where
  toFun w := ⟨reflect u v w.val, reflect_tangent u v w⟩
  invFun w := ⟨reflect v u w.val, reflect_tangent v u w⟩
  map_add' x y := Subtype.ext (map_add (reflect u v) x.val y.val)
  map_smul' a x := Subtype.ext (map_smul (reflect u v) a x.val)
  left_inv w := by
    apply Subtype.ext
    change reflect v u (reflect u v w.val) = w.val
    rw [reflect_comm v u, reflect, reflection_reflection]
  right_inv w := by
    apply Subtype.ext
    change reflect u v (reflect v u w.val) = w.val
    rw [reflect_comm u v, reflect, reflection_reflection]
  norm_map' w := (reflect u v).norm_map w.val

private lemma reflect_continuous (u : Sphere E) (w : (ℝ ∙ u.val)ᗮ) :
    ContinuousAt (fun p : Sphere E × (ℝ ∙ u.val)ᗮ => reflect u p.1 p.2.val) (u, w) := by
  simp only [reflect, reflection_orthogonal_apply, reflection_singleton_apply, RCLike.ofReal_real_eq_id,
    id_eq, two_smul]
  have hu : u.val + u.val ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by simp))
  fun_prop (disch := simp [hu])

private lemma radius_continuous (B : Support E n) (u : Sphere E) (w : (ℝ ∙ u.val)ᗮ) :
    ContinuousAt (fun p : Sphere E × (ℝ ∙ u.val)ᗮ => radius B.s p.1 (reflect u p.1 p.2.val))
      (u, w) := by
  have hc : ContinuousAt (fun p : Sphere E × (ℝ ∙ u.val)ᗮ => p.1.val) (u, w) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
  have hD := (B.smooth u).fderiv_right (m := ∞) (by simp)
  have hDD := hD.fderiv_right (m := ∞) (by simp)
  have hR := reflect_continuous u w
  exact ((((hDD.continuousAt.comp_of_eq hc rfl).clm_apply hR).clm_apply hR).sub
    ((hD.continuousAt.comp_of_eq hc rfl).clm_apply hc)).add ((B.smooth u).continuousAt.comp_of_eq hc rfl)

private lemma diagonal (B : Support E n) (u v : Sphere E) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ u.val)ᗮ, ∀ w : (ℝ ∙ u.val)ᗮ, ‖w‖ = 1 →
      radius B.s v (reflect u v w.val) = ∑ i, B.radii v i * ⟪b i, w⟫ ^ 2 := by
  obtain ⟨e, he⟩ := B.principal v
  refine ⟨e.map (move u v).symm, fun w hw => ?_⟩
  let z := move u v w
  let a : Sphere E := ⟨z.val, by
    rw [mem_sphere, dist_zero_right]
    change ‖move u v w‖ = 1
    rw [LinearIsometryEquiv.norm_map, hw]⟩
  have ho : ⟪v.val, a.val⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp z.prop
  have h := Spherical.radius_unique (hasRadius_ambient v a ho (B.smooth v)) (he a ho)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [OrthonormalBasis.map_apply, LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]
  rfl

/-- Smoothness of the ambient extension ensures continuity of all the ordered
principal radii, also at normals with repeated principal radii. -/
theorem Support.continuous_radii [FiniteDimensional ℝ E] (B : Support E n) :
    Continuous B.radii := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let V := (ℝ ∙ u.val)ᗮ
  let Q : Sphere E → V → ℝ := fun v w => radius B.s v (reflect u v w.val)
  apply tendsto_pi_nhds.mpr
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : ∀ᶠ v in 𝓝 u, ∀ w ∈ sphere (0 : V) 1, dist (Q u w) (Q v w) < ε / 2 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro w _
    have hQ : ContinuousAt Q.uncurry (u, w) := radius_continuous B u w
    have hQ' : ContinuousAt (fun p : Sphere E × V => Q u p.2) (u, w) :=
      hQ.comp_of_eq (f := fun p : Sphere E × V => (u, p.2))
        (continuous_const.prodMk continuous_snd).continuousAt rfl
    exact (hQ'.tendsto.dist hQ.tendsto).eventually (gt_mem_nhds (by simpa using half_pos hε))
  obtain ⟨a, ha⟩ := diagonal B u u
  filter_upwards [hU] with v hv
  obtain ⟨b, hb⟩ := diagonal B u v
  have h (w : V) (hw : ‖w‖ = 1) : |Q u w - Q v w| < ε / 2 := by
    rw [← Real.dist_eq]
    exact hv w (by rw [mem_sphere, dist_zero_right, hw])
  have hu := Spherical.compare_diagonal a b (a := ε / 2) (B.ordered u) (B.ordered v)
    (fun w hw => by rw [← ha w hw, ← hb w hw]; exact
      (sub_le_iff_le_add'.mp (abs_lt.mp (h w hw)).2.le)) i
  have hl := Spherical.compare_diagonal b a (a := ε / 2) (B.ordered v) (B.ordered u)
    (fun w hw => by rw [← hb w hw, ← ha w hw]; exact
      (sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le.mpr (abs_lt.mp (h w hw)).1.le))) i
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ChristoffelMinkowski.WeakLimit
