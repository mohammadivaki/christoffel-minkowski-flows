module

public import ChristoffelMinkowski.RadialEvolution
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables on the unit sphere

The area measure is the image of volume on the punctured unit ball
under radial projection, multiplied by the dimension of the ambient
space. Extend a change of directions homogeneously with degree one.
This extension preserves the norm and its differential is constant on
each open ray. The Euclidean change of variables thus applies to the
angular integral.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped Pointwise ENNReal ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical

variable {n : ℕ}

def punctured (n : ℕ) := ball (0 : Ambient n) 1 \ {0}

theorem measurable_punctured (n : ℕ) : MeasurableSet (punctured n) :=
  measurableSet_ball.diff (measurableSet_singleton _)

theorem measurable_direction : Measurable (directionOf (n := n)) := by
  apply measurable_of_continuousOn_compl_singleton 0
  intro w (hw : w ≠ 0)
  apply ContinuousAt.continuousWithinAt
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply (unit_smooth hw).continuousAt.congr
  filter_upwards [eventually_ne_nhds hw] with x hx
  simp [directionOf, hx]

theorem area_projection (n : ℕ) :
    area n = (Module.finrank ℝ (Ambient n) : ℝ≥0∞) •
      Measure.map directionOf (volume.restrict (punctured n)) := by
  ext s hs
  rw [Measure.toSphere_apply' _ hs, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_direction hs, Measure.restrict_apply (measurable_direction hs)]
  congr 2
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
    have hn : ‖r • u.val‖ = r := by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr.1]
    refine ⟨by rw [mem_preimage, directionOf_pos_smul hr.1]; exact hu, ?_,
      norm_pos_iff.mp (hn.symm ▸ hr.1)⟩
    rw [mem_ball, dist_zero_right, hn]
    exact hr.2
  · rintro ⟨hu, hb, (hn : x ≠ 0)⟩
    exact ⟨‖x‖, ⟨norm_pos_iff.mpr hn, by rwa [mem_ball, dist_zero_right] at hb⟩,
      _, ⟨directionOf x, hu, rfl⟩, norm_smul_directionOf x⟩

theorem angular_integral {g : Directions n → ℝ} (hg : Continuous g) :
    (∫ u, g u ∂area n) = (Module.finrank ℝ (Ambient n) : ℝ) *
      ∫ x in punctured n, g (directionOf x) := by
  rw [area_projection, integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
    integral_map measurable_direction.aemeasurable hg.aestronglyMeasurable]

/-- The extension of a map on the unit sphere that preserves distance from the origin. -/
def cone (f : Directions n → Directions n) (x : Ambient n) : Ambient n :=
  ‖x‖ • (f (directionOf x)).val

theorem cone_dir (f : Directions n → Directions n) (u : Directions n) :
    cone f u.val = (f u).val := by
  rw [cone, direction_unit, norm_eq_of_mem_sphere, one_smul]

theorem cone_scale (f : Directions n → Directions n) (x : Ambient n) {a : ℝ}
    (ha : 0 < a) : cone f (a • x) = a • cone f x := by
  by_cases hx : x = 0
  · simp [hx, cone]
  have he : directionOf (a • x) = directionOf x := by
    calc
      _ = directionOf ((a * ‖x‖) • (directionOf x).val) := by
        rw [mul_smul, norm_smul_directionOf]
      _ = _ := directionOf_pos_smul (mul_pos ha (norm_pos_iff.mpr hx)) _
  rw [cone, he, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_smul, cone]

private theorem cone_deriv {f : Directions n → Directions n}
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ (cone f) u.val)
    (x : Ambient n) (hx : x ≠ 0) :
    HasFDerivAt (cone f) (fderiv ℝ (cone f) (directionOf x).val) x := by
  have hn := norm_pos_iff.mpr hx
  have hd := ((hs (directionOf x)).differentiableAt (by simp)).hasFDerivAt
  have he : ‖x‖⁻¹ • x = (directionOf x).val := by simp [directionOf, hx, unit]
  have hr := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul ‖x‖⁻¹
  have hd' : HasFDerivAt (cone f) (fderiv ℝ (cone f) (directionOf x).val) ((‖x‖⁻¹ • id) x) := by
    change HasFDerivAt _ _ (‖x‖⁻¹ • x)
    rwa [he]
  have ht := (hd'.comp x hr).const_smul ‖x‖
  convert ht using 1
  · funext y
    change cone f y = ‖x‖ • cone f (‖x‖⁻¹ • y)
    rw [cone_scale f y (inv_pos.mpr hn), smul_inv_smul₀ hn.ne']
  · ext v
    simp [smul_inv_smul₀ hn.ne']

private theorem cone_norm (f : Directions n → Directions n) (x : Ambient n) :
    ‖cone f x‖ = ‖x‖ := by simp [cone, norm_smul]

private theorem cone_direction (f : Directions n → Directions n) (x : Ambient n)
    (hx : x ≠ 0) : directionOf (cone f x) = f (directionOf x) :=
  directionOf_pos_smul (norm_pos_iff.mpr hx) _

private theorem cone_image (e : Directions n ≃ₜ Directions n) :
    cone e '' punctured n = punctured n := by
  have hm (f : Directions n → Directions n) (x : Ambient n) (hx : x ∈ punctured n) :
      cone f x ∈ punctured n := by
    refine ⟨?_, norm_ne_zero_iff.mp ?_⟩
    · simpa only [mem_ball, dist_zero_right, cone_norm] using hx.1
    · rw [cone_norm]
      exact norm_ne_zero_iff.mpr hx.2
  refine Set.Subset.antisymm (image_subset_iff.mpr fun x hx => hm e x hx) ?_
  intro x hx
  refine ⟨_, hm e.symm x hx, ?_⟩
  rw [cone, cone_norm, cone_direction e.symm x hx.2, e.apply_symm_apply, norm_smul_directionOf]

private theorem cone_inj (e : Directions n ≃ₜ Directions n) : InjOn (cone e) (punctured n) := by
  intro x hx y hy he
  have hn := congrArg norm he
  rw [cone_norm, cone_norm] at hn
  have hd := congrArg directionOf he
  rw [cone_direction e x hx.2, cone_direction e y hy.2] at hd
  calc
    x = ‖x‖ • (directionOf x).val := (norm_smul_directionOf x).symm
    _ = y := by rw [hn, e.injective hd, norm_smul_directionOf]

/-- The angular Jacobian in terms of the ambient differential. -/
def jacobian (f : Directions n → Directions n) (u : Directions n) : ℝ :=
  |(fderiv ℝ (cone f) u.val).det|

theorem continuous_jacobian {f : Directions n → Directions n}
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ (cone f) u.val) : Continuous (jacobian f) := by
  have hc : Continuous (fun u : Directions n => fderiv ℝ (cone f) u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((hs u).fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (f := Subtype.val) continuous_subtypeVal.continuousAt
  exact (ContinuousLinearMap.continuous_det.comp hc).abs

theorem sphere_change (e : Directions n ≃ₜ Directions n)
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ (cone e) u.val)
    (g : Directions n → ℝ) (hg : Continuous g) :
    (∫ u, g u ∂area n) = ∫ u, g (e u) * jacobian e u ∂area n := by
  have hm := measurable_punctured n
  have hd := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun x hx => (cone_deriv hs x hx.2).hasFDerivWithinAt) (cone_inj e)
    (fun x => g (directionOf x))
  rw [cone_image] at hd
  have hc : Continuous (fun u => g (e u) * jacobian e u) :=
    (hg.comp e.continuous).mul (continuous_jacobian hs)
  rw [angular_integral hg, angular_integral hc, hd]
  refine congrArg (_ * ·) (setIntegral_congr_fun hm fun x hx => ?_)
  rw [cone_direction e x hx.2, smul_eq_mul, mul_comm]
  rfl

/-- It suffices to compute the Jacobian of the inverse change of directions.
The Jacobian identity also proves continuity of the weight. -/
theorem sphere_change_inverse (e : Directions n ≃ₜ Directions n)
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ (cone e.symm) u.val)
    {J : Directions n → ℝ} (hJ : ∀ u, jacobian e.symm (e u) * J u = 1) :
    Continuous J ∧ ∀ g : Directions n → ℝ, Continuous g →
      (∫ u, g u ∂area n) = ∫ u, g (e u) * J u ∂area n := by
  have hc : Continuous J := by
    have he : J = fun u => (jacobian e.symm (e u))⁻¹ := by
      funext u
      exact eq_inv_of_mul_eq_one_right (hJ u)
    rw [he]
    exact ((continuous_jacobian hs).comp e.continuous).inv₀ fun u =>
      left_ne_zero_of_mul_eq_one (hJ u)
  refine ⟨hc, fun g hg => ?_⟩
  have h := sphere_change e.symm hs (fun u => g (e u) * J u) ((hg.comp e.continuous).mul hc)
  rw [h]
  apply integral_congr_ae
  filter_upwards with v
  have hv := hJ (e.symm v)
  rw [e.apply_symm_apply] at hv
  rw [e.apply_symm_apply, mul_assoc, mul_comm (J _), hv, mul_one]

end ChristoffelMinkowski.Continuation.Radial
