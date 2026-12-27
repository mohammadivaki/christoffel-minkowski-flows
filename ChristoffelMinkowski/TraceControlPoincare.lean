module

public import ChristoffelMinkowski.TraceControlSpectral
public import PaperLib.Analysis.Sobolev.SpherePoincare
import TauCeti.Geometry.Euclidean.Volume.Polar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import Mathlib.Analysis.Calculus.ContDiff.RCLike
/-!
# The sphere Poincaré inequality in the support coordinates

We pass between Euclidean Hausdorff measure and the spherical measure
used for the Newton identities. A smooth cutoff permits functions
defined smoothly only near the unit sphere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.AFJ

open Homotopy NewtonInequality

variable {n : ℕ} {B D : WeakLimit.Support (Ambient n) n}

namespace Trace

open TauCeti

variable {f : Ambient n → ℝ}

theorem extension (hf : ∀ u : Directions n, ContDiffAt ℝ ∞ f u.val) :
    ∃ g : Ambient n → ℝ, ContDiff ℝ 1 g ∧ ∀ u : Directions n, g =ᶠ[𝓝 u.val] f := by
  let U := {x | ContDiffAt ℝ 1 f x}
  have ho : IsOpen U := isOpen_setOf_contDiffAt (by simp)
  have hu : sphere (0 : Ambient n) 1 ⊆ U :=
    fun x hx => (hf ⟨x,hx⟩).of_le (m := 1) (by simp)
  obtain ⟨χ,hχ,_,h₁,_,ht⟩ := (isCompact_sphere _ _).exists_contDiff_cutoff_eventuallyEq_one ho hu
  have hd : ContDiffOn ℝ 1 f U := fun x (hx : ContDiffAt ℝ 1 f x) => hx.contDiffWithinAt
  refine ⟨_,hd.contDiff_smul_of_tsupport_subset ho (hχ.of_le (by simp)).contDiffOn ht,?_⟩
  intro u
  filter_upwards [h₁ u.val u.prop] with p hp
  rw [hp,one_smul]

def density (f : Ambient n → ℝ) (u : Directions n) := ‖tangentialGrad f u.val‖ ^ 2

theorem density_cont (hf : ∀ u : Directions n, ContDiffAt ℝ ∞ f u.val) : Continuous (density f) := by
  have hF : Continuous (fun u : Directions n => fderiv ℝ f u.val) :=
    continuous_iff_continuousAt.mpr fun u => ((hf u).continuousAt_fderiv (by simp)).comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt
  have he (u : Directions n) : density f u =
      ‖fderiv ℝ f u.val‖^2 - (fderiv ℝ f u.val u.val)^2 := by
    have hh := norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq_of_norm_eq_one f
      (norm_eq_of_mem_sphere u)
    rw [gradient,LinearIsometryEquiv.norm_map,toDual_symm_apply] at hh
    exact (eq_sub_of_add_eq' hh.symm)
  rw [funext he]
  exact (hF.norm.pow 2).sub ((hF.clm_apply continuous_subtypeVal).pow 2)

theorem density_basis (f : Ambient n → ℝ) (u : Directions n)
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    density f u = ∑ j, (fderiv ℝ f u.val (e j).val)^2 := by
  let X : Tangent u := ⟨tangentialGrad f u.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_self_tangentialGrad _ _)⟩
  change ‖X‖^2 = _
  rw [← e.sum_sq_inner_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ⟪tangentialGrad f u.val,(e j).val⟫^2 = _
  rw [tangentialGrad_of_norm_eq_one _ (norm_eq_of_mem_sphere u),inner_sub_left,
    real_inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e j).prop,
    mul_zero,sub_zero,gradient,toDual_symm_apply]

theorem poincare (hf : ∀ u : Directions n, ContDiffAt ℝ ∞ f u.val)
    (hm : (∫ u : Directions n, f u.val ∂area n) = 0) :
    (n:ℝ) * (∫ u : Directions n, f u.val ^ 2 ∂area n) ≤ ∫ u, density f u ∂area n := by
  obtain ⟨g,hg,he⟩ := extension hf
  have heq (u : Directions n) : g u.val = f u.val := (he u).self_of_nhds
  have hd (u : Directions n) : tangentialGrad g u.val = tangentialGrad f u.val := by
    simp only [tangentialGrad_def,gradient,(he u).fderiv_eq]
  have h := sphere_poincare_tangentialGrad hg (by
    rw [setIntegral_sphere_eq_smul_integral_toSphere 0 zero_lt_one]
    simpa only [one_pow,one_smul,zero_add,heq] using hm)
  rw [setIntegral_sphere_eq_smul_integral_toSphere 0 zero_lt_one,
    setIntegral_sphere_eq_smul_integral_toSphere 0 zero_lt_one] at h
  have hr : (Module.finrank ℝ (Ambient n) : ℝ) - 1 = n := by simp [Ambient]
  rw [hr] at h
  simpa only [one_pow,one_smul,zero_add,heq,hd,density] using h

theorem density_sub_const (f : Ambient n → ℝ) (c : ℝ) (u : Directions n) :
    density (fun x => f x - c) u = density f u := by
  simp only [density,tangentialGrad_def,gradient,fderiv_sub_const]

end Trace
end ChristoffelMinkowski.Spherical.AFJ
