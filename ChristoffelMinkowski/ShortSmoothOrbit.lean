module

public import ChristoffelMinkowski.ShortResidual

/-!
# Spatial smoothness up to the initial time

The inverse function theorem applies to the residual with the time
dependent multiplier held fixed. This gives smooth dependence of the
solution on rotations. A smooth local choice of rotations then yields
spatial regularity as a map into continuous paths.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime Continuation

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f φ : Ambient n → ℝ}
    {D : Problem α k φ s f T c C} {x : Ambient n} {Q : Ambient n → Rotation n}

theorem Problem.smooth_residual (D : Problem α k φ s f T c C) :
    ContDiff ℝ ∞ (Contraction.residual D.P D.Z D.W) :=
  contDiff_id.sub (D.W.contDiff.comp (D.frozen.smooth.sub (fderiv ℝ D.P D.Z).contDiff))

namespace Evolution

variable (U : Evolution D)

theorem rotated_near (h : SmoothRotations Q x) :
    ∀ᶠ y in 𝓝 x, rotate (Q y) U.Y ∈ closedBall D.Z D.R ∧
      rotate (Q y) D.Z ∈ closedBall D.Z D.R := by
  have hm : rotate (Q x) D.Z ∈ ball D.Z (D.R/2) := by
    rw [h.fixed,rotate_one]
    exact mem_ball_self (half_pos D.scales.Rpos)
  filter_upwards [(D.orbit h).continuousAt.eventually (isOpen_ball.mem_nhds hm)] with y hy
  rw [dist_eq_norm] at hy
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_eq_norm]
  have hh := dist_triangle (rotate (Q y) U.Y) (rotate (Q y) D.Z) D.Z
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,← map_sub] at hh
  exact ⟨hh.trans (by linarith [(rotate_norm (Q y) (U.Y - D.Z)).trans U.near,D.scales.Rpos]),
    by linarith [D.scales.Rpos]⟩

theorem smooth_orbit (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) U.Y) x := by
  have hg := (D.smooth_residual.contDiffAt.comp x (D.orbit h)).add
    ((Contraction.response D.W (fderiv ℝ D.P D.Z)).contDiff.contDiffAt.comp x (U.term_orbit h))
  apply D.frozen.smooth_parameter D.scales _ hg
  · filter_upwards [U.rotated_near h] with y hy
    exact ⟨hy.1,U.rotated_equation _ hy.1 hy.2⟩
  · rw [h.fixed,rotate_one]
    linarith [D.scales.Rpos,U.near]

def pathL (u : Directions n) : States n α T →L[ℝ] C(Icc (0:ℝ) T,ℝ) :=
  let L : States n α T →ₗ[ℝ] C(Icc (0:ℝ) T,ℝ) := {
    toFun := fun Y => ⟨fun t => (Y (slabMk u t)).2.1,
      (Y.continuous.comp (continuous_slabMk.comp
        (continuous_const.prodMk continuous_id))).snd.fst⟩
    map_add' := by
      intro Y Z
      ext t
      simp only [ContinuousMap.coe_mk,add_apply,HolderSpace.add_apply]
      rfl
    map_smul' := by
      intro a Y
      ext t
      simp only [ContinuousMap.coe_mk,smul_apply,HolderSpace.smul_apply,
        RingHom.id_apply]
      rfl }
  L.mkContinuous 1 fun Y => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    have hh := Y.norm_apply_le (slabMk u t)
    rw [Prod.norm_def,Prod.norm_def] at hh
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hh)

theorem pathL_apply (u : Directions n) (Y : States n α T) (t : Icc (0:ℝ) T) :
    pathL u Y t = (Y (slabMk u t)).2.1 := rfl

def path (U : Evolution D) (y : Ambient n) := pathL (directionOf y) U.Y

def normalized (U : Evolution D) (t : ℝ) (y : Ambient n) := U.u t (directionOf y).val

theorem path_value (t : Icc (0:ℝ) T) (y : Ambient n) : U.path y t = U.normalized t y := by
  rw [path,pathL_apply,U.trace]
  rfl

theorem normalized_value (t : ℝ) (u : Directions n) : U.normalized t u.val = U.u t u.val := by
  rw [normalized,direction_unit]

theorem normalized_ray (t : ℝ) (u : Directions n) (r : ℝ) (hr : 0 < r) :
    U.normalized t (r • u.val) = U.normalized t u.val := by
  rw [normalized_value,normalized,directionOf_pos_smul hr]

theorem smooth_path (u : Directions n) : ContDiffAt ℝ ∞ U.path u.val := by
  obtain ⟨Q,hq,hl,hr,he⟩ := LabelFlow.local_rotations u
  have h : SmoothRotations Q u.val := ⟨hq,hl,hr⟩
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply ((pathL u).contDiff.contDiffAt.comp u.val (U.smooth_orbit h)).congr_of_eventuallyEq
  filter_upwards [he,eventually_ne_nhds hu] with y hy hy₀
  ext1 t
  rw [U.path_value,normalized,Function.comp_apply,pathL_apply,rotate_slabMk,conjugate_apply,
    U.trace]
  change U.u t (directionOf y).val = U.u t (Q y u.val)
  rw [directionOf,dite_eq_right hy₀,hy]
  rfl

theorem normalized_spatial (t : Icc (0:ℝ) T) (u : Directions n) :
    ContDiffAt ℝ ∞ (U.normalized t) u.val := by
  let L : C(Icc (0:ℝ) T,ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have he : U.normalized t = L ∘ U.path := (funext (U.path_value t)).symm
  rw [he]
  exact L.contDiff.contDiffAt.comp _ (U.smooth_path u)

end Evolution

end ChristoffelMinkowski.Short

