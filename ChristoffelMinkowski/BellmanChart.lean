module

public import ChristoffelMinkowski.RayDerivatives

/-!
# The chart in (6.4) and the difference quotients of Lemma 6.2

In a round orthonormal frame at y, project the affine tangent plane
radially to the unit sphere. Since the extension of the radius is
constant on rays, its restriction to this plane is the function in the
chart. Thus its first and second derivatives are ambient derivatives
in the fixed frame, even away from the origin of the chart.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n : ℕ} {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
  {t : ℝ} {G : Graph W z I}

theorem onRays (hg : G.RadiallyConstant) (ht : t ∈ I) : OnRays (G.ρ t) := by
  refine ⟨fun x hx => ?_,fun x _ hr => hg t ht x _ hr⟩
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  have he := G.smooth t ht ⟨_,unit_mem hx⟩
  have hh := he.comp (f := fun w => ‖x‖⁻¹ • w) x
    (ContDiffAt.const_smul _ contDiffAt_id)
  exact hh.congr_of_eventuallyEq (Eventually.of_forall fun w => (hg t ht w _ hp).symm)

namespace BellmanChart

abbrev Basis (n : ℕ) := Directions n → Fin n → Ambient n

variable {e : Basis n} {y : Directions n}

def basis (a : Fin n → Ambient n) : (Fin n → ℝ) →L[ℝ] Ambient n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => ∑ j, x j • a j
    map_add' := by intro x z; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul] }

theorem basis_apply (a : Fin n → Ambient n) (x : Fin n → ℝ) :
    basis a x = ∑ j, x j • a j := rfl

theorem basis_direction (a : Fin n → Ambient n) (j : Fin n) :
    basis a (Continuation.direction j) = a j := by
  simp [basis_apply,Continuation.direction,Pi.single_apply,ite_smul]

def point (e : Basis n) (y : Directions n) (x : Fin n → ℝ) := y.val + basis (e y) x

def map (e : Basis n) : ChartMap n := fun y x => directionOf (point e y x)

@[simp] theorem point_zero (e : Basis n) (y : Directions n) : point e y 0 = y.val := by
  simp [point]

@[simp] theorem map_zero (e : Basis n) (y : Directions n) : map e y 0 = y := by
  rw [map,point_zero,direction_unit]

theorem point_deriv (e : Basis n) (y : Directions n) (x : Fin n → ℝ) :
    HasFDerivAt (point e y) (basis (e y)) x :=
  (basis (e y)).hasFDerivAt.const_add _

theorem point_orthogonal (he : Newton.Frame y.val (e y)) (x : Fin n → ℝ) :
    ⟪y.val,point e y x⟫ = 1 := by
  simp [point,basis_apply,inner_add_right,inner_sum,real_inner_smul_right,he.normal]

theorem point_ne (he : Newton.Frame y.val (e y)) (x : Fin n → ℝ) : point e y x ≠ 0 := by
  intro h
  have hh := point_orthogonal he x
  simp [h] at hh

theorem value (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant) (ht : t ∈ I)
    (x : Fin n → ℝ) : G.ρ t (map e y x).val = G.ρ t (point e y x) := by
  have h := point_ne he x
  rw [map,directionOf,dite_eq_right h]
  exact hg t ht _ _ (inv_pos.mpr (norm_pos_iff.mpr h))

theorem smooth (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant) (ht : t ∈ I)
    (x : Fin n → ℝ) : ContDiffAt ℝ ∞ (fun q => G.ρ t (map e y q).val) x := by
  simp only [value he hg ht]
  exact ((onRays hg ht).smooth _ (point_ne he x)).comp (f := point e y) x
    (contDiffAt_const.add (basis (e y)).contDiff.contDiffAt)

theorem gradient (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant) (ht : t ∈ I)
    (x : Fin n → ℝ) : fderiv ℝ (fun q => G.ρ t (map e y q).val) x =
      (fderiv ℝ (G.ρ t) (point e y x)).comp (basis (e y)) := by
  simp only [value he hg ht]
  exact ((((onRays hg ht).smooth _ (point_ne he x)).differentiableAt
    (by simp)).hasFDerivAt.comp x (point_deriv e y x)).fderiv

theorem hessian (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant) (ht : t ∈ I)
    (x : Fin n → ℝ) (j l : Fin n) :
    iteratedFDeriv ℝ 2 (fun q => G.ρ t (map e y q).val) x
      ![Continuation.direction j,Continuation.direction l] =
    fderiv ℝ (fderiv ℝ (G.ρ t)) (y.val + ∑ i, x i • e y i) (e y j) (e y l) := by
  let F := fun q => G.ρ t (map e y q).val
  have hs := smooth he hg ht x
  have hd := ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const (Continuation.direction l) x)
  have h₀ := (onRays hg ht).smooth _ (point_ne he x)
  have h₁ := ((((h₀.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp x (point_deriv e y x))).clm_apply
      (hasFDerivAt_const (e y l) x)
  have hh : (fun q => fderiv ℝ F q (Continuation.direction l)) =ᶠ[𝓝 x]
      (fun q => fderiv ℝ (G.ρ t) (point e y q) (e y l)) :=
    Eventually.of_forall fun q => by
      simp only [F,gradient he hg ht,ContinuousLinearMap.comp_apply,basis_direction]
  have h := DFunLike.congr_fun (hd.unique (h₁.congr_of_eventuallyEq hh))
    (Continuation.direction j)
  rw [iteratedFDeriv_two_apply]
  simpa [basis_direction] using! h

end BellmanChart

end ChristoffelMinkowski.Continuation.Radial
