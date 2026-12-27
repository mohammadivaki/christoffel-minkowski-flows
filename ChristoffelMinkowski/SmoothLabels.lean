module

public import ChristoffelMinkowski.NormalParameters
public import ChristoffelMinkowski.InitialSphere
public import ChristoffelMinkowski.ParameterInverse

/-!
# Smoothness of the normal parametrization

A tangent vector to the original parametrization is orthogonal to the
supporting normal. The inverse function theorem applies after extending
the parametrization in the normal direction. We apply this construction
to both parametrizations of the hypersurface.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t a : ℝ}

/-- Smoothness in local ambient extensions on the unit sphere. -/
def SmoothOnSphere (f : Directions n → Directions n) : Prop :=
  ∀ x : Directions n, ∃ Z : Ambient n → Ambient n, ContDiffAt ℝ ∞ Z x.val ∧
    ∀ᶠ y : Directions n in 𝓝 x, Z y.val = (f y).val

theorem gauss_immersed {B : WeakLimit.Support (Ambient n) n} (hs : B.Strict) :
    Immersed B.embedding := by
  refine ⟨B.gauss, fun u => ⟨rfl, B.gauss_smooth u, ?_⟩⟩
  intro v hv w hw he
  have h : B.dGauss u ⟨v,hv⟩ = B.dGauss u ⟨w,hw⟩ := Subtype.ext he
  exact congrArg Subtype.val ((B.dGauss_bijective hs u).1 h)

private theorem smooth_change {X : C(Directions n, Ambient n)} {ν : Directions n → Directions n}
    (hi : Immersed X) (ho : Embedding.Outward X ν)
    (e : Directions n ≃ₜ Directions n) (Y : Ambient n → Ambient n)
    (hY : ∀ u : Directions n, ContDiffAt ℝ ∞ Y u.val)
    (he : ∀ u : Directions n, Y u.val = X (e u)) : SmoothOnSphere e := by
  intro u
  obtain ⟨f, hf, h⟩ := immersed_inverse hi ho (e u)
  rw [← he u] at hf
  refine ⟨f ∘ Y, hf.comp _ (hY u), ?_⟩
  filter_upwards [(e.continuous.tendsto u).eventually h] with z hz
  rw [Function.comp_apply, he]
  exact hz

/-- At each time the transition between the two parametrizations of the
centered and scaled surface is smooth in both directions. -/
theorem smooth_normal_parameters {B : WeakLimit.Support (Ambient n) n} (hs : B.Strict)
    (hw : SolvesAt k φ W t) {c : Ambient n} (ha : 0 < a)
    (hr : range B.embedding = range (fun y => a • ((W t).X y - c))) :
    ∃ ν : Directions n ≃ₜ Directions n, (∀ y, ν y = (W t).ν y) ∧
      SmoothOnSphere ν ∧ SmoothOnSphere ν.symm ∧
      ∀ u, B.embedding u = a • ((W t).X (ν.symm u) - c) := by
  obtain ⟨ν, hn, he⟩ := normal_parameters hs hw ha hr
  refine ⟨ν, hn, ?_, ?_, he⟩
  · obtain ⟨Z, hz⟩ := hw.smooth
    refine smooth_change (gauss_immersed hs) (B.embedding_outward hs) ν
      (fun w => a • (Z w - c)) (fun u =>
        ContDiffAt.const_smul a ((hz u).2.1.sub (contDiffAt_const (c := c)))) ?_
    intro u
    rw [(hz u).1, he, ν.symm_apply_apply]
  · refine smooth_change hw.smooth hw.outward ν.symm
      (fun w => a⁻¹ • B.gauss w + c) (fun u =>
        (ContDiffAt.const_smul a⁻¹ (B.gauss_smooth u)).add (contDiffAt_const (c := c))) ?_
    intro u
    change a⁻¹ • B.embedding u + c = _
    rw [he, inv_smul_smul₀ ha.ne', sub_add_cancel]

end ChristoffelMinkowski.Spherical
