module

public import ChristoffelMinkowski.PaperSphere
public import ChristoffelMinkowski.Zhang

/-!
# An example for the nonnecessity statement in Section 1

For every dimension and degree we use the same quartic support.
Its radii are at least 1/4. The estimates at a pole and at two
directions making angle π/3 with that pole suffice for the example.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Paper.Quartic

open Spherical Homotopy TauCeti.PDE

variable {n k : ℕ} (a : Directions n)

def support (u : Directions n) : ℝ := 1 + ⟪a.val,u.val⟫ ^ 4 / 4

theorem smooth_support : Paper.Smooth (support a) := by
  intro u
  refine ⟨fun x => 1 + ⟪a.val,x⟫ ^ 4 / 4, ?_, Eventually.of_forall fun _ => rfl⟩
  exact contDiffAt_const.add (((contDiffAt_const.inner ℝ contDiffAt_id).pow 4).div_const 4)

theorem even_support : Function.Even (support a) := by
  intro u
  simp only [support, coe_neg_sphere, inner_neg_right]
  ring

theorem support_pos (u : Directions n) : 0 < support a u := by
  unfold support
  positivity

/-- The support Hessian on an arbitrary unit tangent vector. -/
theorem has_radius (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (support a)
      (1 - 3 * ⟪a.val,u.val⟫ ^ 4 / 4 + 3 * ⟪a.val,u.val⟫ ^ 2 * ⟪a.val,v.val⟫ ^ 2) := by
  let x (t : ℝ) := Real.cos t * ⟪a.val,u.val⟫ + Real.sin t * ⟪a.val,v.val⟫
  let d (t : ℝ) := -Real.sin t * ⟪a.val,u.val⟫ + Real.cos t * ⟪a.val,v.val⟫
  have hx (t : ℝ) : HasDerivAt x (d t) t :=
    ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)
  have hd : HasDerivAt d (-⟪a.val,u.val⟫) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.mul_const ⟪a.val,u.val⟫).add
      ((Real.hasDerivAt_cos 0).mul_const ⟪a.val,v.val⟫))
  refine ⟨fun t => x t ^ 3 * d t, Eventually.of_forall fun t => ?_, ?_⟩
  · simp only [support, circle, inner_add_right, real_inner_smul_right]
    refine ((((hx t).fun_pow 4).div_const 4).const_add 1).congr_deriv ?_
    norm_num
    ring
  · refine (((hx 0).fun_pow 3).mul hd).congr_deriv ?_
    norm_num [x,d,support]
    ring

theorem support_radius (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    Paper.radius (support a) u v ho =
       1 - 3 * ⟪a.val,u.val⟫ ^ 4 / 4 + 3 * ⟪a.val,u.val⟫ ^ 2 * ⟪a.val,v.val⟫ ^ 2 :=
  Paper.radius_eq (has_radius a u v ho)

theorem radius_lower (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    1 / 4 ≤ Paper.radius (support a) u v ho := by
  have h : |⟪a.val,u.val⟫| ≤ 1 := by simpa using abs_real_inner_le_norm a.val u.val
  have h₄ : ⟪a.val,u.val⟫ ^ 4 ≤ 1 := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
      pow_le_one₀ (n := 4) (abs_nonneg _) h
  rw [support_radius]
  linarith [show 0 ≤ 3 * ⟪a.val,u.val⟫ ^ 2 * ⟪a.val,v.val⟫ ^ 2 by positivity]

/-- The extension homogeneous of degree one. -/
def extension (x : Ambient n) : ℝ := ‖x‖ + ⟪a.val,x⟫ ^ 4 / (4 * ‖x‖ ^ 3)

theorem at_unit (u : Directions n) : extension a u.val = support a u := by
  simp [extension,support]

theorem smooth_extension (x : Ambient n) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (extension a) x := by
  have hn : ContDiffAt ℝ ∞ (fun x : Ambient n => ‖x‖) x := contDiffAt_id.norm ℝ hx
  exact hn.add (((contDiffAt_const.inner ℝ contDiffAt_id).pow 4).div
    (contDiffAt_const.mul (hn.pow 3)) (by simp [hx]))

theorem regular : Zhang.Regular (extension a) where
  even x := by
    rw [extension,extension,norm_neg,inner_neg_right]
    ring
  hom t ht x := by
    rcases ht.eq_or_lt with rfl|ht
    · simp [extension]
    by_cases hx : x = 0
    · simp [hx,extension]
    rw [extension,extension,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht.le]
    have hn := norm_pos_iff.mpr hx
    field_simp
  c2 x hx := (smooth_extension a x hx).of_le (by simp)

theorem positive : Zhang.Positive (extension a) where
  value u := by rw [at_unit]; exact support_pos a u
  tangent u v h := by
    have hr := WeakLimit.hasRadius_ambient u v h (smooth_extension a _ (Zhang.dir_ne u))
    simp only [at_unit,WeakLimit.radius,(regular a).euler (Zhang.dir_ne u),sub_add_cancel] at hr
    exact (show (0:ℝ) < 1 / 4 by norm_num).trans_le
      ((radius_lower a u v h).trans_eq (Paper.radius_eq hr))

def datum (k : ℕ) := Zhang.P k (extension a)

theorem prescribed (hk : 0 < k) (hkn : k ≤ n) : Prescribed k (support a) (datum a k) := by
  simpa only [at_unit] using! Zhang.prescribed_of_positive hk hkn (regular a) (positive a)

theorem datum_pos (hk : 0 < k) (hkn : k ≤ n) (u : Directions n) :
    0 < datum a k u := Zhang.P_pos hk hkn (regular a) (positive a) u

theorem smooth_datum (k : ℕ) : Smooth (datum a k) := by
  intro u
  let f := extension a
  refine ⟨fun x => elemSymmMatrix k (hessianMatrix f x),?_,Eventually.of_forall fun _ => rfl⟩
  have hh := ((smooth_extension a _ (Zhang.dir_ne u)).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)
  have he : hessianMatrix f = Zhang.coordinates n ∘ fderiv ℝ (fderiv ℝ f) :=
    funext fun _ => (Zhang.coordinates_hess _ _).symm
  simp only [he]
  exact (Hessian.density_smooth k).contDiffAt.comp _
    ((Zhang.coordinates n).contDiff.contDiffAt.comp _ hh)

theorem moment (k : ℕ) : (∫ u : Directions n, datum a k u • u.val ∂area n) = 0 := by
  let R : Ambient n ≃ₗᵢ[ℝ] Ambient n := LinearIsometryEquiv.neg ℝ
  have he := (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (fun u => datum a k u • u.val)
  change (∫ u : Directions n, datum a k (-u) • -u.val ∂area n) = _ at he
  have h (u : Directions n) : datum a k (-u) = datum a k u := Zhang.P_even k (regular a) u
  simp only [h,smul_neg,integral_neg] at he
  have hz : (2 : ℝ) • (∫ u : Directions n, datum a k u • u.val ∂area n) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact he.symm
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

theorem body {α : ℝ} (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1) :
    ∃ K : ConvexBody (Ambient n), Zhang.GaugeBoundary α K ∧ K.innerSupportFun = extension a ∧
      Zhang.Prescribes k K (datum a k) := by
  obtain ⟨K,_,_,he⟩ := Zhang.body_of_positive (regular a) (positive a)
  refine ⟨K,(Zhang.bodyClass_iff_gauge_boundary hα ha).mp (Zhang.bodyClass_iff.mpr ?_),he,?_⟩
  · rw [he]
    exact ⟨positive a,Zhang.bound_of_smooth (regular a) (smooth_extension a) hα ha⟩
  · simp only [Zhang.Prescribes,he,at_unit]
    exact prescribed a hk hkn

end ChristoffelMinkowski.Paper.Quartic

