module

public import ChristoffelMinkowski.InitialHypersurfaceRadii

/-!
# Equivalent hypotheses on the initial hypersurface

The support formulation in Theorem 1.1 is equivalent to the usual
geometric assumptions of a smooth embedding onto the boundary of a
strictly convex body with positive definite second fundamental form.
Both implications concern the initial hypersurface alone.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation Homotopy

variable {n : ℕ} {X : C(Directions n, Ambient n)} {K : Set (Ambient n)}
    {u y w : Directions n}

theorem strictInitial_of_hypersurface (hi : Function.Injective X) (hm : Immersed X)
    (hk : IsCompact K) (hc : StrictConvex ℝ K) (hn : (interior K).Nonempty)
    (hr : range X = frontier K)
    (hp : ∀ y u : Directions n, Embedding.Contact X u y →
      ∀ (v : Directions n) (ho : ⟪y.val,v.val⟫ = 0),
        deriv (deriv (fun t => ⟪X (circle y v ho t),u.val⟫)) 0 < 0) : StrictInitial X :=
  InitialHypersurface.strictInitial ⟨hi,hm,⟨K,hk,hc,hn,hr⟩,hp⟩

namespace StrictInitial

theorem boundary (h : StrictInitial X) :
    let K := Approximation.body (Embedding.support X)
    IsCompact K ∧ StrictConvex ℝ K ∧ (interior K).Nonempty ∧ range X = frontier K := by
  have : Nonempty (Directions n) := directions_nonempty _
  choose ν hν using h.supporting
  have ho : Embedding.Outward X ν :=
    ⟨hν,h.width,fun y => immersed_tangent h.immersion (hν y)⟩
  let s := Embedding.support X
  choose r hr using h.radii
  have hp : Prescribed 1 s (fun v => pk 1 (r v)) := fun v => ⟨_,hr v,rfl⟩
  have hk := Approximation.compact_body s.continuous
  have hm (y) : X y ∈ Approximation.body s := fun u =>
    (Embedding.support_max X u).2 (mem_range_self y)
  refine ⟨hk,?_,embedding_interior ho hp,?_⟩
  · intro x hx y hy hne a b ha hb hab
    refine (Approximation.mem_interior_iff s.continuous).mpr ?_
    intro u
    rw [gap,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply sub_pos.mpr
    have he : a * s u + b * s u = s u := by rw [← add_mul,hab,one_mul]
    rcases (hx u).eq_or_lt with he' | hlt
    · have hlt : ⟪y,u.val⟫ < s u := (hy u).lt_of_ne fun hf =>
        hne (eq_of_supporting_plane hp hx hy u he' hf)
      exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left he'.le ha.le)
        (mul_lt_mul_of_pos_left hlt hb)).trans_eq he
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left (hy u) hb.le)).trans_eq he
  · apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      refine ⟨subset_closure (hm y),fun hi => ?_⟩
      have hg := (Approximation.mem_interior_iff s.continuous).mp hi (ν y)
      exact (sub_pos.mp hg).ne (Embedding.contact_value (hν y)).symm
    · intro x hx
      have hz : x ∈ Approximation.body s := hk.isClosed.frontier_subset hx
      have hn := mt (Approximation.mem_interior_iff s.continuous (z := x)).mpr hx.2
      push Not at hn
      obtain ⟨u,hu⟩ := hn
      have he : ⟪x,u.val⟫ = s u := le_antisymm (hz u) (sub_nonpos.mp hu)
      obtain ⟨y,hy⟩ := (Embedding.support_max X u).1
      exact ⟨y,eq_of_supporting_plane hp (hm y) hz u hy he⟩

theorem initialHypersurface (h : StrictInitial X) : InitialHypersurface X :=
  ⟨h.injective,h.immersion,⟨_,h.boundary⟩,h.positiveSecondForm⟩

end StrictInitial

theorem strictInitial_iff_initialHypersurface : StrictInitial X ↔ InitialHypersurface X :=
  ⟨StrictInitial.initialHypersurface,InitialHypersurface.strictInitial⟩

end ChristoffelMinkowski.Spherical
