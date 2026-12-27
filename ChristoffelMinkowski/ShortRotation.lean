module

public import ChristoffelMinkowski.ShortClassical
public import ChristoffelMinkowski.LabelFlowResponse
public import ChristoffelMinkowski.LabelFlowSection

/-!
# Orthogonal transformations on the parabolic Hölder space

Rotating the argument and conjugating the matrix of radii preserve
the Hölder norm. We use both transformations in the same coordinates
as the linear Cauchy problem.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T : ℝ} {n : ℕ}

abbrev Rotation (n : ℕ) := Ambient n ≃ₗᵢ[ℝ] Ambient n

def rotatePoint (Q : Rotation n) (x : Directions n) : Directions n :=
  ⟨Q x.val,by simp⟩

def rotateSlab (Q : Rotation n) (p : Cyl (Directions n) T) : Cyl (Directions n) T :=
  slabMk (rotatePoint Q p.val.space) (slabTime p)

theorem rotateSlab_lip (Q : Rotation n) :
    LipschitzWith 1 (rotateSlab (T := T) Q) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [slab_dist,slab_dist p q,NNReal.coe_one,one_mul]
  simp only [rotateSlab,space_slabMk,time_slabMk,coe_slabTime]
  change dist (Q p.val.space.val) (Q q.val.space.val) + _ ≤ dist p.val.space.val q.val.space.val + _
  rw [Q.isometry.dist_eq]

abbrev matrixOf (Q : Rotation n) : Endomorphism n :=
  Q.toContinuousLinearEquiv.toContinuousLinearMap

def conjugate (Q : Rotation n) : State n →L[ℝ] State n :=
  (matrixOf Q.symm).prodMap ((ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.compL ℝ (Ambient n) (Ambient n) (Ambient n) (matrixOf Q.symm)).comp
      ((ContinuousLinearMap.compL ℝ (Ambient n) (Ambient n) (Ambient n)).flip (matrixOf Q))))

theorem conjugate_apply (Q : Rotation n) (z : State n) :
    conjugate Q z = (Q.symm z.1,z.2.1,(matrixOf Q.symm).comp (z.2.2.comp (matrixOf Q))) := rfl

theorem conjugate_norm (Q : Rotation n) : ‖conjugate Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul,conjugate_apply,Prod.norm_def,Prod.norm_def,Prod.norm_def,Prod.norm_def]
  simp only [Q.symm.norm_map]
  apply max_le_max le_rfl (max_le_max le_rfl _)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖Q.symm (z.2.2 (Q x))‖ ≤ _
  rw [Q.symm.norm_map]
  exact (z.2.2.le_opNorm _).trans_eq (by rw [Q.norm_map])

theorem conjugate_state (Q : Rotation n) (f : Ambient n → ℝ) (x : Ambient n) :
    conjugate Q (state f (Q x)) = state (f ∘ Q) x := by
  rw [conjugate_apply,LabelFlow.state_rotate]
  exact Prod.ext (Q.symm_apply_apply x) rfl

theorem conjugate_variation (Q : Rotation n) (f : Ambient n → ℝ) (x : Ambient n) :
    conjugate Q (variation f (Q x)) = variation (f ∘ Q) x := by
  have he := conjugate_state Q f x
  rw [state_eq,state_eq,map_add] at he
  have hz : conjugate Q (Q x,0,0) = (x,0,0) := by
    rw [conjugate_apply]
    simp
  rw [hz] at he
  exact add_left_cancel he

def rotate (Q : Rotation n) : States n α T →L[ℝ] States n α T :=
  (HolderSpace.compLeftL (conjugate Q)).comp (HolderSpace.compLipschitzL _ (rotateSlab_lip Q))

theorem rotate_apply (Q : Rotation n) (Y : States n α T) (p) :
    rotate Q Y p = conjugate Q (Y (rotateSlab Q p)) := by
  rw [rotate,ContinuousLinearMap.comp_apply,HolderSpace.compLeftL_apply,
    HolderSpace.compLipschitzL_apply]

theorem rotate_slabMk (Q : Rotation n) (Y : States n α T) (x : Directions n) (t : Icc (0:ℝ) T) :
    rotate Q Y (slabMk x t) = conjugate Q (Y (slabMk (rotatePoint Q x) t)) := by
  rw [rotate_apply,rotateSlab,space_slabMk,slabTime_slabMk]

theorem rotate_norm (Q : Rotation n) (Y : States n α T) : ‖rotate Q Y‖ ≤ ‖Y‖ := by
  rw [rotate,ContinuousLinearMap.comp_apply]
  refine ((HolderSpace.compLeftL _).le_of_opNorm_le
    ((HolderSpace.norm_compLeftL_le _).trans (conjugate_norm Q)) _).trans ?_
  rw [one_mul]
  exact ((HolderSpace.compLipschitzL _ _).le_of_opNorm_le
    (HolderSpace.norm_compLipschitzL_le_one _) Y).trans_eq (one_mul _)

@[simp] theorem rotate_one (Y : States n α T) : rotate 1 Y = Y := by
  ext1 p
  have h : rotateSlab 1 p = p := slabMk_space_slabTime p
  rw [rotate_apply,h,conjugate_apply]
  rfl

structure SmoothRotations (Q : Ambient n → Rotation n) (x : Ambient n) : Prop where
  fixed : Q x = 1
  direct : ContDiffAt ℝ ∞ (fun y => matrixOf (Q y)) x
  inverse : ContDiffAt ℝ ∞ (fun y => matrixOf (Q y).symm) x

theorem SmoothRotations.conjugate_smooth {Q : Ambient n → Rotation n} {x : Ambient n}
    (h : SmoothRotations Q x) : ContDiffAt ℝ ∞ (fun y => conjugate (Q y)) x := by
  rw [← contDiffWithinAt_univ,contDiffWithinAt_clm_apply]
  intro z
  apply ContDiffAt.contDiffWithinAt
  simp only [conjugate_apply]
  exact (h.inverse.clm_apply contDiffAt_const).prodMk (contDiffAt_const.prodMk
    (h.inverse.clm_comp (contDiffAt_const.clm_comp h.direct)))

theorem rotate_state {f : Ambient n → ℝ} {Y : States n α T}
    (h : ∀ p, Y p = state f p.val.space.val) (Q : Rotation n) (p) :
    rotate Q Y p = state (f ∘ Q) p.val.space.val := by
  rw [rotate_apply,h,rotateSlab,space_slabMk]
  exact conjugate_state Q _ _

theorem rotate_variation {f : Ambient n → ℝ} {Y : States n α T}
    (h : ∀ p, Y p = variation f p.val.space.val) (Q : Rotation n) (p) :
    rotate Q Y p = variation (f ∘ Q) p.val.space.val := by
  rw [rotate_apply,h,rotateSlab,space_slabMk]
  exact conjugate_variation Q _ _

end ChristoffelMinkowski.Short

