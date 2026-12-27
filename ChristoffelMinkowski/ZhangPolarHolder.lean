module

public import ChristoffelMinkowski.ZhangPolarInverse
public import ChristoffelMinkowski.ZhangComposition
import Mathlib.Tactic.FunProp

/-!
# Hölder estimates for the differential of the contact map

The differential is constant on rays. Composition with a nonvanishing
$C^1$ map therefore reduces to composition with a Lipschitz map between
unit spheres. Inversion of the differential preserves the Hölder exponent
because its range is compact and consists of invertible maps.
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

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

structure Holder (α : ℝ) (z : Directions n → E) : Prop where
  continuous : Continuous z
  estimate : ∃ C, Control α C z

namespace Holder

variable {z : Directions n → E} {w : Directions n → F}

theorem pair (hz : Holder α z) (hw : Holder α w) :
    Holder α (fun u => (z u, w u)) := by
  obtain ⟨_, h⟩ := hz.estimate
  obtain ⟨_, h'⟩ := hw.estimate
  exact ⟨hz.continuous.prodMk hw.continuous, _, h.prod h'⟩

theorem congr (hz : Holder α z) {w : Directions n → E}
    (h : ∀ u, z u = w u) : Holder α w := funext h ▸ hz

theorem map [NormedSpace ℝ E] [NormedSpace ℝ F] (hz : Holder α z) (G : E → F)
    (hG : ∀ u, ContDiffAt ℝ 1 G (z u)) : Holder α (G ∘ z) := by
  have hc : Continuous (G ∘ z) := continuous_iff_continuousAt.mpr fun u =>
    (hG u).continuousAt.comp hz.continuous.continuousAt
  obtain ⟨L, hL⟩ := compact_lip (F' := G) (isCompact_range hz.continuous)
    (by rintro _ ⟨u,rfl⟩; exact hG u)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨C,hC⟩ := hz.estimate
  refine ⟨hc, max B (L*C), fun u => (hB u (mem_univ _)).trans (le_max_left _ _), ?_⟩
  intro u v
  refine (hL.norm_sub_le (mem_range_self u) (mem_range_self v)).trans
    ((mul_le_mul_of_nonneg_left (hC.holder u v) L.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem of_c1 [NormedSpace ℝ E] (hα : 0 < α) (ha : α < 1) {G : Ambient n → E}
    (hG : ∀ u : Directions n, ContDiffAt ℝ 1 G u.val) :
    Holder α (fun u : Directions n => G u.val) := by
  have hc : Continuous (fun u : Directions n => G u.val) :=
    continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt.comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨L, hL⟩ := compact_lip (F' := G) (isCompact_sphere _ _) (fun x hx => hG ⟨x,hx⟩)
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc, max B ((L:ℝ)*2), fun u => (hB u (mem_univ _)).trans (le_max_left _ _), ?_⟩
  intro u v
  refine (hL.norm_sub_le u.prop v.prop).trans
    ((mul_le_mul_of_nonneg_left (chord u v hα ha) L.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

theorem precomp (hα : 0 < α) (hz : Holder α z) (G : Ambient n → Ambient n)
    (hG : ∀ u : Directions n, ContDiffAt ℝ 1 G u.val)
    (hm : ∀ u : Directions n, G u.val ∈ sphere (0 : Ambient n) 1) :
    Holder α (fun u => z ⟨G u.val, hm u⟩) := by
  let ψ : Directions n → Directions n := fun u => ⟨G u.val, hm u⟩
  have hc : Continuous ψ := Continuous.subtype_mk
    (continuous_iff_continuousAt.mpr fun u => (hG u).continuousAt.comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt) hm
  obtain ⟨L, hL⟩ := compact_lip (F' := G) (isCompact_sphere _ _) (fun x hx => hG ⟨x,hx⟩)
  obtain ⟨B,hB⟩ := hz.estimate
  refine ⟨hz.continuous.comp hc, max B (B * (L:ℝ)^α),
    fun u => (hB.bound (ψ u)).trans (le_max_left _ _), ?_⟩
  intro u v
  have he := Real.rpow_le_rpow (norm_nonneg _) (hL.norm_sub_le u.prop v.prop) hα.le
  refine (hB.holder (ψ u) (ψ v)).trans ((mul_le_mul_of_nonneg_left he hB.nonneg).trans ?_)
  rw [Real.mul_rpow L.coe_nonneg (norm_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)

end Holder

abbrev End (n : ℕ) := Ambient n →L[ℝ] Ambient n

def rankOne (f : Ambient n → ℝ) (x : Ambient n) :=
  (fderiv ℝ f x).smulRight (gradient f x)

theorem holder_first (hα : 0 < α) (ha : α < 1) (hf : Regular f) :
    Holder α (fun u : Directions n => (f u.val, rankOne f u.val)) := by
  apply Holder.pair
  · exact Holder.of_c1 hα ha fun u => (hf.at_dir u).of_le (by simp)
  · apply Holder.of_c1 hα ha
    intro u
    exact ((hf.at_dir u).fderiv_right le_rfl).smulRight (gradient_c1 hf (dir_ne u))

theorem holder_A (hα : 0 < α) (ha : α < 1) (hf : Bound α C f) :
    Holder α (fun u : Directions n => A f u.val) := by
  have hh : Holder α (fun u : Directions n => fderiv ℝ (fderiv ℝ f) u.val) :=
    ⟨hf.toRegular.cont_second, _, hf.second⟩
  let G := fun z : (ℝ × End n) × Form n =>
    z.1.1 • ((riesz n).symm.toContinuousLinearMap.comp z.2) + z.1.2
  have hG : ContDiff ℝ 1 G := by unfold G; fun_prop
  refine (((holder_first hα ha hf.toRegular).pair hh).map G
    (fun _ => hG.contDiffAt)).congr fun u => ?_
  rw [derivative_transform hf.toRegular (dir_ne u), derivative_gradient hf.toRegular (dir_ne u)]
  rfl

private theorem coordinates_norm (b : Form n) : ‖coordinates n b‖ ≤ ‖b‖ := by
  refine (Matrix.norm_le_iff (norm_nonneg b)).mpr fun i j => ?_
  change ‖b (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ‖b‖
  have h (v w : Ambient n) := ContinuousLinearMap.le_of_opNorm_le _ (b.le_opNorm v) w
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem bound_of_second (hf : Regular f)
    (hh : Holder α (fun u : Directions n => fderiv ℝ (fderiv ℝ f) u.val)) :
    ∃ B, Bound α B f := by
  obtain ⟨B,hB⟩ := hh.estimate
  have hc : Control α B (fun u : Directions n => hessianMatrix f u.val) := by
    simp_rw [← coordinates_hess]
    refine ⟨fun u => (coordinates_norm _).trans (hB.bound u), fun u v => ?_⟩
    rw [← map_sub]
    exact (coordinates_norm _).trans (hB.holder u v)
  obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.cont_value.continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.cont_first.continuousOn
  exact ⟨max (max a b) B, hf,
    fun u => (ha u (mem_univ _)).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun u => (hb u (mem_univ _)).trans ((le_max_right _ _).trans (le_max_left _ _)),
    hc.mono (le_max_right _ _)⟩

theorem bound_of_holder_A (hα : 0 < α) (ha : α < 1) (hf : Regular f) (hp : Positive f)
    (hA : Holder α (fun u : Directions n => A f u.val)) :
    ∃ B, Bound α B f := by
  let G := fun z : (ℝ × End n) × End n =>
    (riesz n).toContinuousLinearMap.comp (z.1.1⁻¹ • (z.2 - z.1.2))
  have hG (z : (ℝ × End n) × End n) (hz : z.1.1 ≠ 0) : ContDiffAt ℝ 1 G z := by
    unfold G
    exact contDiffAt_const.clm_comp
      ((contDiffAt_fst.fst.inv hz).smul (contDiffAt_snd.sub contDiffAt_fst.snd))
  have hh : Holder α (fun u : Directions n => fderiv ℝ (fderiv ℝ f) u.val) := by
    refine (((holder_first hα ha hf).pair hA).map G
      (fun u => hG _ (hp.value u).ne')).congr fun u => ?_
    change (riesz n).toContinuousLinearMap.comp
      ((f u.val)⁻¹ • (A f u.val - (fderiv ℝ f u.val).smulRight (gradient f u.val))) = _
    rw [derivative_transform hf (dir_ne u), add_sub_cancel_right, inv_smul_smul₀ (hp.value u).ne',
      derivative_gradient hf (dir_ne u)]
    exact ContinuousLinearMap.ext fun v => (riesz n).apply_symm_apply _
  exact bound_of_second hf hh

end Polar
end ChristoffelMinkowski.Zhang
