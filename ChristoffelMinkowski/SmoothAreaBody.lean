module

public import ChristoffelMinkowski.ConeSupport
public import ChristoffelMinkowski.NewtonGeometry
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

/-!
# The convex body of a smooth support function

The homogeneous extension of the prescribed support is the support function
of its convex body. The differential of the inverse Gauss map is the
tangential Hessian of this extension.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Introduction

open Spherical ConvexBody

variable {n : ℕ}

open Continuation

variable (B : WeakLimit.Support (Ambient n) n)

/-- The compact convex body cut out by the supporting half-spaces of $B$. -/
def supportBody : ConvexBody (Ambient n) :=
  ⟨Approximation.body (fun u => B.s u.val), Approximation.convex_body _,
    Approximation.compact_body (Newton.Smooth.cont B.smooth),
    ⟨0, fun u => by simpa using (B.positive u).le⟩⟩

theorem supportBody_inside : (0 : Ambient n) ∈ interior (supportBody B : Set (Ambient n)) := by
  apply (Approximation.mem_interior_iff (Newton.Smooth.cont B.smooth)).mpr
  exact fun u => by simpa [Homotopy.gap] using B.positive u

/-- The boundary of the body is the hypersurface parametrized by the inverse Gauss map. -/
theorem supportBody_frontier (hs : B.Strict) :
    StrictConvex ℝ (supportBody B : Set (Ambient n)) ∧
      range B.embedding = frontier (supportBody B : Set (Ambient n)) :=
  ⟨B.body_strictConvex hs, B.embedding_frontier hs⟩

theorem supportBody_sphere (hs : B.Strict) (u : Directions n) :
    (supportBody B).innerSupportFun u.val = B.s u.val := by
  obtain ⟨x, hx, he⟩ := (supportBody B).exists_mem_inner_eq_innerSupportFun u.val
  refine le_antisymm (he.ge.trans ((B.body_support hs).inner_le hx u)) ?_
  exact (B.gauss_normal u).ge.trans
    (inner_le_innerSupportFun u.val (B.gauss_mem (B.body_support hs) u))

theorem supportBody_homogeneous (hs : B.Strict) :
    (supportBody B).innerSupportFun = Cone.support B := by
  funext x
  by_cases hx : x = 0
  · simp [hx, Cone.support]
  have h := (supportBody B).innerSupportFun_smul_of_nonneg (unit x) (norm_nonneg x)
  rw [Cone.norm_unit hx, supportBody_sphere B hs ⟨_, unit_mem hx⟩] at h
  exact h

private theorem gradient_derivative (u : Directions n) (v w : Ambient n) :
    ⟪fderiv ℝ (gradient (Cone.support B)) u.val v, w⟫ =
      fderiv ℝ (fderiv ℝ (Cone.support B)) u.val v w := by
  let L := (toDual ℝ (Ambient n)).toContinuousLinearEquiv
  have hd := ((Cone.smooth B (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)
  have he : fderiv ℝ (gradient (Cone.support B)) u.val =
      L.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (Cone.support B)) u.val) :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp u.val hd.hasFDerivAt).fderiv
  rw [he, ContinuousLinearMap.comp_apply]
  exact toDual_symm_apply

/-- The eigenvectors and principal radii used in the paper diagonalize the
tangential Hessian of the homogeneous support function. -/
theorem supportBody_hessian (hs : B.Strict) (u : Directions n) :
    tangentialHessian (supportBody B).innerSupportFun u.val = B.dGauss u := by
  rw [supportBody_homogeneous B hs]
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [inner_tangentialHessian_eq, gradient_derivative,
    Cone.second B hs (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0)) _ _ u (by simp [unit]),
    norm_eq_of_mem_sphere u, inv_one,
    ← (Newton.basis B u).sum_repr' (B.dGauss u v), sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_mul, real_inner_smul_left, B.dGauss_component, real_inner_comm v (Newton.basis B u i),
    real_inner_comm w (Newton.basis B u i)]
  rfl

theorem supportBody_isC2Plus (hs : B.Strict) : (supportBody B).IsC2Plus := by
  refine isC2Plus_iff.mpr ⟨?_, fun u v hv => ?_⟩
  · rw [supportBody_homogeneous B hs]
    exact fun _ hx => ((Cone.smooth B hx).of_le (by simp)).contDiffWithinAt
  · rw [← inner_tangentialHessian_eq, supportBody_hessian B hs,
      ← (Newton.basis B u).sum_repr' (B.dGauss u v), sum_inner]
    have hn : ∃ i, ⟪Newton.basis B u i, v⟫ ≠ 0 := by
      by_contra! h
      apply hv
      rw [← (Newton.basis B u).sum_repr' v]
      simp [h]
    obtain ⟨j, hj⟩ := hn
    simp_rw [real_inner_smul_left, B.dGauss_component, mul_assoc, ← sq]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hs u i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hs u j) (sq_pos_of_ne_zero hj)⟩

end ChristoffelMinkowski.Introduction
