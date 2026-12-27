module

public import ChristoffelMinkowski.ZhangPolarContact
import Mathlib.Tactic.Linarith

/-!
# The Hessian of the squared support

For $F=f^2/2$ the form $D^2F$ is homogeneous of degree zero.
Its positive definiteness is equivalent to that of $D^2f$ on the
tangent spaces. In one direction we remove the radial part of a vector.
In the other we subtract a radial vector so that the differential of
$f$ vanishes on the difference.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}
variable {α C : ℝ} {K : ConvexBody (Ambient n)} {x y : Ambient n}

namespace Polar

def riesz (n : ℕ) : Ambient n ≃L[ℝ] StrongDual ℝ (Ambient n) := (toDual ℝ (Ambient n)).toContinuousLinearEquiv

def A (f : Ambient n → ℝ) (x : Ambient n) : Ambient n →L[ℝ] Ambient n :=
  fderiv ℝ (transform f) x

theorem gradient_c1 (hf : Regular f) (hx : x ≠ 0) : ContDiffAt ℝ 1 (gradient f) x :=
  (riesz n).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x
    ((hf.c2 x hx).fderiv_right (m := 1) le_rfl)

theorem transform_c1 (hf : Regular f) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (transform f) x :=
  ((hf.c2 x hx).of_le (by simp : (1 : ℕ∞ω) ≤ 2)).smul (gradient_c1 hf hx)

theorem derivative_gradient (hf : Regular f) (hx : x ≠ 0) :
    fderiv ℝ (gradient f) x =
      (riesz n).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) :=
  ((riesz n).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (((hf.c2 x hx).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem derivative_transform (hf : Regular f) (hx : x ≠ 0) :
    A f x = f x • fderiv ℝ (gradient f) x + (fderiv ℝ f x).smulRight (gradient f x) :=
  (((hf.c2 x hx).differentiableAt two_ne_zero).hasFDerivAt.smul
    ((gradient_c1 hf hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv

theorem A_smul (hf : Regular f) (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    A f (a • x) = A f x := by
  rw [derivative_transform hf (smul_ne_zero ha.ne' hx), derivative_transform hf hx,
    hf.hom a ha.le, gradient_smul_of_pos hf.c2_on hf.homogeneous hx ha,
    fderiv_gradient_smul_of_pos hf.c2_on hf.homogeneous hx ha, hf.fderiv_smul hx ha,
    mul_comm a, mul_smul, smul_inv_smul₀ ha.ne']

theorem quadratic (hf : Regular f) (hx : x ≠ 0) (v : Ambient n) :
    ⟪A f x v,v⟫ = f x * ⟪fderiv ℝ (gradient f) x v,v⟫ + (fderiv ℝ f x v)^2 := by
  rw [derivative_transform hf hx]
  change ⟪f x • fderiv ℝ (gradient f) x v + fderiv ℝ f x v • gradient f x, v⟫ = _
  rw [inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_gradient_left, sq]

theorem shift (hf : Regular f) (hx : x ≠ 0) (v : Ambient n) (a : ℝ) :
    ⟪fderiv ℝ (gradient f) x (v - a • x),v - a • x⟫ =
      ⟪fderiv ℝ (gradient f) x v,v⟫ := by
  rw [map_sub, map_smul, fderiv_gradient_self hf.c2_on hf.homogeneous hx,
    smul_zero, sub_zero, inner_sub_right, real_inner_smul_right,
    inner_fderiv_gradient_symm hf.c2_on hx v x,
    fderiv_gradient_self hf.c2_on hf.homogeneous hx, inner_zero_right, mul_zero, sub_zero]

private theorem A_pos_sphere (hf : Regular f) (hp : Positive f) (u : Directions n)
    (v : Ambient n) (hv : v ≠ 0) : 0 < ⟪A f u.val v,v⟫ := by
  let a := ⟪u.val,v⟫
  let w : Tangent u := ⟨v - a • u.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere u, one_pow, mul_one, sub_self])⟩
  rw [quadratic hf (dir_ne u)]
  by_cases hw : w = 0
  · have he : v = a • u.val := sub_eq_zero.mp (congrArg Subtype.val hw)
    have ha : a ≠ 0 := by
      intro h
      rw [h, zero_smul] at he
      exact hv he
    rw [he, map_smul, fderiv_gradient_self hf.c2_on hf.homogeneous (dir_ne u), smul_zero,
      inner_zero_left, mul_zero, zero_add, map_smul, smul_eq_mul, hf.euler (dir_ne u)]
    exact sq_pos_of_ne_zero (mul_ne_zero ha (hp.value u).ne')
  rw [← shift hf (dir_ne u) v a]
  exact add_pos_of_pos_of_nonneg (mul_pos (hp.value u) (hp.gradient_pos hf u w hw)) (sq_nonneg _)

theorem A_pos (hf : Regular f) (hp : Positive f) (hx : x ≠ 0)
    (v : Ambient n) (hv : v ≠ 0) : 0 < ⟪A f x v,v⟫ := by
  have he := A_smul hf hx (inv_pos.mpr (norm_pos_iff.mpr hx))
  rw [← he]
  exact A_pos_sphere hf hp ⟨_, Continuation.unit_mem hx⟩ v hv

theorem A_invertible (hf : Regular f) (hp : Positive f) (hx : x ≠ 0) :
    (A f x).IsInvertible := by
  have hi : (A f x).toLinearMap.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun v h => ?_
    by_contra hv
    have hh := A_pos hf hp hx v hv
    change A f x v = 0 at h
    simp [h] at hh
  have hs : (A f x).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
      (LinearMap.ker_eq_bot.mp hi))
  exact ⟨ContinuousLinearEquiv.ofBijective (A f x) hi hs, rfl⟩

theorem positive_of_A (hf : Regular f) (hp : ∀ u : Directions n, 0 < f u.val)
    (hA : ∀ u : Directions n, ∀ v : Ambient n, v ≠ 0 → 0 < ⟪A f u.val v,v⟫) :
    Positive f := by
  refine ⟨hp, fun u v ho => ?_⟩
  let a := fderiv ℝ f u.val v.val / f u.val
  have hw : v.val - a • u.val ≠ 0 := by
    intro h
    have hh := congrArg (fun z => ⟪z,v.val⟫) h
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, ho, inner_zero_left, mul_zero, sub_zero, one_pow] at hh
    exact one_ne_zero hh
  have hh := hA u _ hw
  have hz : fderiv ℝ f u.val (v.val - a • u.val) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hf.euler (dir_ne u), div_mul_cancel₀ _ (hp u).ne',
      sub_self]
  rw [quadratic hf (dir_ne u), shift hf (dir_ne u), hz, zero_pow (by decide), add_zero,
    hf.gradient_derivative] at hh
  exact pos_of_mul_pos_right hh (hp u).le

end Polar
end ChristoffelMinkowski.Zhang
