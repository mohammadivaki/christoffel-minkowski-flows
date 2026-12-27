module

public import ChristoffelMinkowski.EndpointConvexBall

/-!
# The boundary and the second fundamental form at the endpoint

An immersion of the sphere in positive dimension has positive width
in every direction. Thus each supporting normal is unique. The
enclosing tangent balls imply uniqueness of the point in each
supporting plane and strict negativity of the second derivative of
the height at every contact.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint

open Continuation Homotopy InitialHypersurface

variable {n : ℕ} {R : ℝ} {X : C(Directions n, Ambient n)}

/-- If the image lay in a hyperplane, a linear functional tangent
to that plane could not have a maximum on the immersed sphere. -/
theorem width_of_immersion (hn : 0 < n) (hi : Immersed X) (u : Directions n) :
    0 < Embedding.support X u + Embedding.support X (-u) := by
  have : Nonempty (Directions n) := ⟨u⟩
  by_contra! hle
  have he (y) : ⟪X y,u.val⟫ = Embedding.support X u := by
    have hh : ⟪X y,(-u).val⟫ ≤ Embedding.support X (-u) :=
      (Embedding.support_max X _).2 (mem_range_self y)
    rw [coe_neg_sphere,inner_neg_right] at hh
    exact le_antisymm ((Embedding.support_max X u).2 (mem_range_self y)) (by linarith)
  obtain ⟨_,e,_⟩ := principal_constant u one_pos
  let i : Fin n := ⟨0,hn⟩
  let v : Directions n :=
    ⟨e i,by rw [mem_sphere,dist_zero_right]; exact e.norm_eq_one i⟩
  have ho : ⟪u.val,v.val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  obtain ⟨y,hy⟩ := (Embedding.support_max X v).1
  have hc : Embedding.Contact X u y := fun z => ((he z).trans (he y).symm).le
  obtain ⟨c,hc',hd⟩ := immersed_tangent hi hc v.val ho
  have hm : IsLocalMax (fun r => ⟪X (c r),v.val⟫) 0 := by
    refine Eventually.of_forall fun r => ?_
    dsimp only at hy ⊢
    rw [hc',hy]
    exact (Embedding.support_max X v).2 (mem_range_self (c r))
  have hz := hm.hasDerivAt_eq_zero (hd.inner ℝ (hasDerivAt_const _ v.val))
  simp at hz

theorem positive_of_balls (hR : 0 < R) (hi : Immersed X)
    (hb : ∀ y u, Embedding.Contact X u y → Enclosed X y u R) :
    PositiveSecondForm X := by
  intro y u hc v ho
  have : Nonempty (Directions n) := ⟨u⟩
  let c := circle y v ho
  have h₀ : c 0 = y := Subtype.ext (by simp [c,circle])
  have hs := radial_smooth hi y
  let w := fderiv ℝ (radial X) y.val v.val
  have hn : w ≠ 0 := by
    intro he
    have hz : v.val = 0 := tangent_immersion hi (radial_value X) y hs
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
  obtain ⟨_,hr,_⟩ := ballSupport_prescribed (X y) u hR u
  exact height_neg (Y := fun t => X (c t)) hY hv hn
    (by rw [h₀,ballSupport_value]) (fun t => hb y u hc (c t)) hr

/-- It suffices to have a tangent ball at each label. Convexity
and the sign of the second fundamental form are conclusions. -/
theorem initial_of_balls (hn : 0 < n) (hR : 0 < R)
    (hj : Function.Injective X) (hi : Immersed X)
    (hb : ∀ y, ∃ u, Enclosed X y u R) : InitialHypersurface X := by
  have : Nonempty (Directions n) := directions_nonempty _
  choose ν hν using hb
  have ho : Embedding.Outward X ν :=
    ⟨fun y => (hν y).contact,width_of_immersion hn hi,
      fun y => immersed_tangent hi (hν y).contact⟩
  have hall (y u) (h : Embedding.Contact X u y) : Enclosed X y u R :=
    ho.unique u y h ▸ hν y
  let s := Embedding.support X
  let K := Approximation.body s
  have hk : IsCompact K := Approximation.compact_body s.continuous
  have hm (y) : X y ∈ K := fun u => (Embedding.support_max X u).2 (mem_range_self y)
  have he (u) : ∃ y, ∀ x ∈ K, ⟪x,u.val⟫ = s u → X y = x := by
    obtain ⟨y,hy⟩ := (Embedding.support_max X u).1
    have hc : Embedding.Contact X u y := fun z =>
      ((Embedding.support_max X u).2 (mem_range_self z)).trans_eq hy.symm
    exact ⟨y,fun _ => (hall y u hc).unique hR⟩
  have hc : StrictConvex ℝ K := by
    intro x hx y hy hne a b ha hb' hab
    refine (Approximation.mem_interior_iff s.continuous).mpr ?_
    intro u
    rw [gap,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply sub_pos.mpr
    have he' : a * s u + b * s u = s u := by rw [← add_mul,hab,one_mul]
    rcases (hx u).eq_or_lt with heq | hlt
    · obtain ⟨z,hz⟩ := he u
      have hlt : ⟪y,u.val⟫ < s u := (hy u).lt_of_ne fun hf =>
        hne ((hz x hx heq).symm.trans (hz y hy hf))
      exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left heq.le ha.le)
        (mul_lt_mul_of_pos_left hlt hb')).trans_eq he'
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left (hy u) hb'.le)).trans_eq he'
  have hin : (interior K).Nonempty := by
    obtain ⟨y⟩ := directions_nonempty n
    have hne : X y ≠ X (-y) := by
      intro heq
      have H := congrArg (fun v : Directions n => ⟪y.val,v.val⟫) (hj heq)
      norm_num [inner_neg_right] at H
    exact ⟨_,hc (hm y) (hm (-y)) hne (show (0:ℝ) < 1 / 2 by norm_num)
      (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num)⟩
  refine ⟨hj,hi,⟨K,hk,hc,hin,?_⟩,positive_of_balls hR hi hall⟩
  apply Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    refine ⟨subset_closure (hm y),fun h => ?_⟩
    have hg := (Approximation.mem_interior_iff s.continuous).mp h (ν y)
    exact (sub_pos.mp hg).ne (Embedding.contact_value (hν y).contact).symm
  · intro x hx
    have hz : x ∈ K := hk.isClosed.frontier_subset hx
    have h := mt (Approximation.mem_interior_iff s.continuous (z := x)).mpr hx.2
    push Not at h
    obtain ⟨u,hu⟩ := h
    obtain ⟨y,hy⟩ := he u
    exact ⟨y,hy x hz (le_antisymm (hz u) (sub_nonpos.mp hu))⟩

end ChristoffelMinkowski.Spherical.Endpoint
