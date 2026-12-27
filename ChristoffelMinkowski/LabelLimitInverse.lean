module

public import ChristoffelMinkowski.LabelLimitSphere
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Smoothness of the inverse at the limit

The uniform limit of the normal maps is surjective by compactness. The
lower chord bound preserves injectivity and rules out the loss of rank
by comparison with a finite-time diffeomorphism.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation
namespace Decay

variable {n : ℕ} {N : ℝ → Directions n → Directions n}
    {V : ℝ → Ambient n → Ambient n} {t : ℝ} {ν : Directions n → Directions n}

theorem extend_smooth (hs : ContDiffOn ℝ ∞ (extend ν) (tube n)) (u : Directions n) :
    ContDiffAt ℝ ∞ (extend ν) u.val :=
  hs.contDiffAt ((tube_open n).mem_nhds (tube_sphere n u.prop))

theorem continuous_limit (hs : ContDiffOn ℝ ∞ (extend ν) (tube n)) :
    Continuous ν := by
  apply continuous_iff_continuousAt.mpr
  intro u
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact ((extend_smooth hs u).continuousAt.comp (x := u)
    continuous_subtypeVal.continuousAt).congr (Eventually.of_forall fun v => on_direction ν v)

theorem surjective_limit (hd : ∀ t > 0, Function.Surjective (N t))
    (hc : Continuous ν)
    (hν : TendstoUniformlyOn (fun t => extend (N t)) (extend ν) atTop (tube n)) :
    Function.Surjective ν := by
  intro u
  change u ∈ range ν
  rw [← (isCompact_range hc).isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((Metric.tendstoUniformlyOn_iff.mp hν) ε hε)).exists
  obtain ⟨y,hy⟩ := hd t ht u
  have hb := ht' y.val (tube_sphere _ y.prop)
  rw [on_direction,on_direction,hy] at hb
  exact ⟨ν y,mem_range_self y,(dist_comm _ _).trans_lt hb⟩

theorem transfer_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hd : HasDerivAt g 0 0)
    (hh : ∀ t, ‖f t - f 0‖ ≤ 2 * ‖g t - g 0‖) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hd ⊢
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun t => 2 * ‖slope g 0 t‖) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using hd.norm.const_mul (2:ℝ)
  refine squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) ht
  simp only [slope_def_module,norm_smul]
  rw [mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (hh t) (norm_nonneg _)

variable {e : Directions n ≃ₜ Directions n}

theorem injective_limit
    (hh : ∀ u v, ‖(e u).val - (e v).val‖ ≤ 2 * ‖(ν u).val - (ν v).val‖) :
    Function.Injective ν := by
  intro u v h
  have h₀ := hh u v
  rw [h,sub_self,norm_zero,mul_zero] at h₀
  exact e.injective (Subtype.ext (sub_eq_zero.mp
    (norm_eq_zero.mp (le_antisymm h₀ (norm_nonneg _)))))

theorem kernel_limit (he : SmoothOnSphere e.symm)
    (hs : ContDiffOn ℝ ∞ (extend ν) (tube n))
    (hh : ∀ u v, ‖(e u).val - (e v).val‖ ≤ 2 * ‖(ν u).val - (ν v).val‖)
    (u : Directions n) (w : Ambient n) (hw : w ∈ Tangent u)
    (hz : fderiv ℝ (extend ν) u.val w = 0) : w = 0 := by
  obtain ⟨γ,hγ,hd⟩ := InitialSphere.tangent u w
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw)
  have hg := ((extend_smooth hs (γ 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun t => (γ t).val) 0 hd
  simp only [Function.comp_def,hγ,on_direction,hz] at hg
  have hf : HasDerivAt (fun t => (e (γ t)).val) 0 0 :=
    transfer_zero hg (fun t => hh (γ t) (γ 0))
  obtain ⟨Z,hZ,hz'⟩ := he (e (γ 0))
  have hc : ContinuousAt (fun t => e (γ t)) 0 :=
    e.continuous.continuousAt.comp (IsInducing.subtypeVal.continuousAt_iff.mpr hd.continuousAt)
  have hd' := (hZ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hf
  rw [map_zero] at hd'
  apply hd.unique
  apply hd'.congr_of_eventuallyEq
  filter_upwards [hc.eventually hz'] with t ht
  rw [Function.comp_apply,ht,e.symm_apply_apply]

theorem homeo_limit (hd : ∀ t > 0, Function.Surjective (N t))
    (he : SmoothOnSphere e.symm)
    (hs : ContDiffOn ℝ ∞ (extend ν) (tube n))
    (hν : TendstoUniformlyOn (fun t => extend (N t)) (extend ν) atTop (tube n))
    (hh : ∀ u v, ‖(e u).val - (e v).val‖ ≤ 2 * ‖(ν u).val - (ν v).val‖) :
    ∃ b : Directions n ≃ₜ Directions n, (∀ y, b y = ν y) ∧
      SmoothOnSphere b ∧ SmoothOnSphere b.symm := by
  have hc := continuous_limit hs
  have h : Labels (extend ν) ν := by
    refine ⟨on_direction ν,⟨injective_limit hh,surjective_limit hd hc hν⟩,
      extend_smooth hs,?_⟩
    intro u v hv w hw heq
    apply sub_eq_zero.mp
    apply kernel_limit he hs hh u _ ((Tangent u).sub_mem hv hw)
    rw [map_sub,heq,sub_self]
  let b := (show Continuous (Equiv.ofBijective ν h.bijective) from hc).homeoOfEquivCompactToT2
  refine ⟨b,fun y => rfl,fun x => ⟨extend ν,h.smooth x,
    Eventually.of_forall (on_direction ν)⟩,?_⟩
  intro x
  have hval (u : Directions n) : extend ν (b.symm u).val = u.val :=
    (on_direction ν _).trans (congrArg Subtype.val (b.apply_symm_apply _))
  obtain ⟨f,hf,hi⟩ := smooth_left_inverse (b.symm x) (h.smooth _) (h.injective _)
    (ν (b.symm x)) (fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h.tangent _ w hw))
  rw [hval] at hf
  refine ⟨f,hf,?_⟩
  filter_upwards [(b.symm.continuous.tendsto x).eventually hi] with z hz
  rwa [hval] at hz

end Decay

end ChristoffelMinkowski.LabelFlow
