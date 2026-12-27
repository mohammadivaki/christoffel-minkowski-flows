module

public import ChristoffelMinkowski.InitialHypersurfaceCurvature
public import ChristoffelMinkowski.PrincipalFrame

/-!
# Principal radii of the initial hypersurface

At a point of support, the differential of the original parametrization
maps its tangent space onto the tangent hyperplane. Each unit vector
of that hyperplane can thus be used as the velocity in the comparison
of heights. We apply the comparison in an eigenbasis of the support
Hessian.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Homotopy

variable {n : ℕ} {X : C(Directions n, Ambient n)} {K : Set (Ambient n)}
    {u y w : Directions n}

namespace InitialHypersurface

theorem smooth_velocity (hi : Immersed X) (hc : Embedding.Contact X u y)
    (w : Directions n) (ho : ⟪u.val,w.val⟫ = 0) :
    ∃ c : ℝ → Directions n, c 0 = y ∧
      ContDiffAt ℝ ∞ (fun t => X (c t)) 0 ∧ HasDerivAt (fun t => X (c t)) w.val 0 := by
  let L := fderiv ℝ (radial X) y.val
  have hs := radial_smooth hi y
  have he (v : Tangent y) :
      ∃ c : ℝ → Directions n, c 0 = y ∧ ContDiffAt ℝ ∞ (fun t => X (c t)) 0 ∧
        HasDerivAt (fun t => X (c t)) (L v.val) 0 := by
    obtain ⟨c,hc',hsm,hd⟩ := SmoothMaximum.curve y v.val
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop)
    have h₀ : ContDiffAt ℝ ∞ (radial X) (c 0).val := by rwa [hc']
    have hv := (h₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (c t).val) 0 hd
    refine ⟨c,hc',?_,?_⟩
    · simpa only [Function.comp_def,radial_value] using h₀.comp
        (f := fun t => (c t).val) 0 hsm
    · simpa only [Function.comp_def,radial_value,hc',L] using hv
  have ht (v : Tangent y) : L v.val ∈ Tangent u := by
    obtain ⟨c,hc',_,hd⟩ := he v
    have hm : IsLocalMax (fun t => ⟪X (c t),u.val⟫) 0 :=
      Eventually.of_forall fun t => by simpa only [hc'] using hc (c t)
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm]
    simpa using hm.hasDerivAt_eq_zero (hd.inner ℝ (hasDerivAt_const _ u.val))
  let A : Tangent y →ₗ[ℝ] Tangent u :=
    (L.toLinearMap.comp (Tangent y).subtype).codRestrict (Tangent u) ht
  have hdim (a : Directions n) : Module.finrank ℝ (Tangent a) = n := by
    let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := n) (norm_ne_zero_iff.mp (by simp))
  have ha : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hdim y).trans (hdim u).symm)).mp
    have hinj := tangent_immersion hi (radial_value X) y hs
    exact fun a b he => Subtype.ext (hinj a.prop b.prop (congrArg Subtype.val he))
  obtain ⟨v,hv⟩ := ha (tangentVector u w ho)
  have heq : L v.val = w.val := congrArg Subtype.val hv
  rw [← heq]
  exact he v

theorem positive_radius (h : InitialHypersurface X) (u w : Directions n)
    (ho : ⟪u.val,w.val⟫ = 0) :
    0 < WeakLimit.radius (maximumHeight X) u w.val := by
  have : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max X u).1
  have hc : Embedding.Contact X u y := fun z =>
    ((Embedding.support_max X u).2 (mem_range_self z)).trans_eq hy.symm
  obtain ⟨c,hc',hs,hv⟩ := smooth_velocity h.immersion hc w ho
  have hr := WeakLimit.hasRadius_ambient u w ho (h.smooth_height u)
  rw [maximumHeight_value] at hr
  exact radius_pos hs hv (by rw [hc']; exact hy)
    (fun t z => (Embedding.support_max X z).2 (mem_range_self (c t))) hr

theorem radii (h : InitialHypersurface X) (u : Directions n) :
    ∃ r, PrincipalRadii (Embedding.support X) u r := by
  obtain ⟨r,e,he⟩ := diagonalize_radius h.smooth_height u
  refine ⟨r,?_,e,?_⟩
  · intro i
    let v : Directions n := ⟨e i, by rw [mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
    have ho : ⟪u.val,v.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    have hp := (h.positive_radius u v ho).trans_eq (he (e i) (e.norm_eq_one i))
    simpa only [e.inner_eq_ite,ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),
      mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using hp
  · intro v ho
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    rw [← he (tangentVector u v ho) hn,← maximumHeight_value]
    exact WeakLimit.hasRadius_ambient u v ho (h.smooth_height u)

theorem strictInitial (h : InitialHypersurface X) : StrictInitial X :=
  ⟨h.injective,h.immersion,h.supporting,h.radii⟩

end InitialHypersurface

open InitialHypersurface

theorem StrictInitial.positiveSecondForm (h : StrictInitial X) : PositiveSecondForm X := by
  intro y u hc v ho
  have : Nonempty (Directions n) := ⟨u⟩
  let c := circle y v ho
  have h₀ : c 0 = y := Subtype.ext (by simp [c,circle])
  have hs := radial_smooth h.immersion y
  let w := fderiv ℝ (radial X) y.val v.val
  have hn : w ≠ 0 := by
    intro he
    have hz : v.val = 0 := tangent_immersion h.immersion (radial_value X) y hs
      (tangentVector y v ho).prop (Submodule.zero_mem _) (by rw [map_zero]; exact he)
    exact (norm_ne_zero_iff.mp (by simp : ‖v.val‖ ≠ 0)) hz
  have hs₀ : ContDiffAt ℝ ∞ (radial X) (c 0).val := by rwa [h₀]
  have hY : ContDiffAt ℝ ∞ (fun t => X (c t)) 0 := by
    simpa only [Function.comp_def,radial_value] using hs₀.comp
      (f := fun t => (c t).val) 0 (circle_smooth y v ho)
  have hv : HasDerivAt (fun t => X (c t)) w 0 := by
    have hh := (hs₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (c t).val) 0 (circle_velocity y v ho)
    simpa only [Function.comp_def,radial_value,h₀,w] using hh
  obtain ⟨_,hr⟩ := h.radii u
  exact height_neg (Y := fun t => X (c t)) hY hv hn (by rw [h₀,Embedding.contact_value hc])
    (fun t z => (Embedding.support_max X z).2 (mem_range_self (c t))) hr

end ChristoffelMinkowski.Spherical
