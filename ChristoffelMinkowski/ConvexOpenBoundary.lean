module

public import ChristoffelMinkowski.ConvexOpenBasic

/-!
# Recovering the convex boundary from the supporting planes

For each supporting plane, the points strictly below the plane
together with its unique contact point form a convex set. This
property of the image therefore passes to its convex hull.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper.ConvexOpen
open Spherical Continuation Homotopy

open InnerProductSpace

variable {n : ℕ} {Y : C(Directions n, Ambient n)} {c : Ambient n}

def Inside (Y : C(Directions n, Ambient n)) (c : Ambient n) : Prop :=
  ∀ y u, Embedding.Contact Y u y → 0 < ⟪Y y - c,u.val⟫

theorem exists_inside (h : InitialHypersurface Y) : ∃ c, Inside Y c := by
  obtain ⟨K,hk,_,⟨c,hc⟩,hr⟩ := h.boundary
  refine ⟨c,fun y u h' => ?_⟩
  obtain ⟨z,hz,hz'⟩ := InitialHypersurface.height_below_max hc u
  rw [inner_sub_left]
  exact sub_pos.mpr (hz'.trans_le (InitialHypersurface.maximum_on_body hk hr h' z hz))

theorem body_subset_hull (Y : C(Directions n, Ambient n)) :
    Approximation.body (Embedding.support Y) ⊆ convexHull ℝ (range Y) := by
  have : Nonempty (Directions n) := directions_nonempty _
  intro x hx
  by_contra hn
  obtain ⟨f,r,hf,hx'⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (range Y)) (isCompact_range Y.continuous).convexHull.isClosed hn
  have he (y) : f (Y y) < f x :=
    (hf _ (subset_convexHull ℝ (range Y) (mem_range_self y))).trans hx'
  have hne : f ≠ 0 := by
    obtain ⟨y⟩ := directions_nonempty n
    intro h
    exact (he y).ne (by simp [h])
  let w := (toDual ℝ (Ambient n)).symm f
  have hw : w ≠ 0 := (map_ne_zero_iff _ (toDual ℝ (Ambient n)).symm.injective).mpr hne
  let u : Directions n := ⟨‖w‖⁻¹ • w,by simp [norm_smul,hw]⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max Y u).1
  have hle : ⟪x,u.val⟫ ≤ ⟪Y y,u.val⟫ := (hx u).trans_eq hy.symm
  rw [real_inner_comm,real_inner_comm u.val (Y y)] at hle
  simp only [u,w,real_inner_smul_left,toDual_symm_apply] at hle
  exact (mul_lt_mul_of_pos_left (he y)
    (inv_pos.mpr (norm_pos_iff.mpr hw))).not_ge hle

theorem face_singleton {y u : Directions n}
    (h : ∀ z, z ≠ y → ⟪Y z,u.val⟫ < ⟪Y y,u.val⟫)
    {x : Ambient n} (hx : x ∈ Approximation.body (Embedding.support Y))
    (he : ⟪x,u.val⟫ = ⟪Y y,u.val⟫) : Y y = x := by
  let S := {z : Ambient n | ⟪z,u.val⟫ < ⟪Y y,u.val⟫ ∨ Y y = z}
  have hm : range Y ⊆ S := by
    rintro _ ⟨z,rfl⟩
    by_cases hz : z = y
    · exact Or.inr (congrArg Y hz.symm)
    · exact Or.inl (h z hz)
  have hc : Convex ℝ S := by
    refine convex_iff_pairwise_pos.mpr ?_
    intro z hz w hw hne a b ha hb hab
    left
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have he' : a * ⟪Y y,u.val⟫ + b * ⟪Y y,u.val⟫ = ⟪Y y,u.val⟫ := by
      rw [← add_mul,hab,one_mul]
    rcases hz with hz|rfl
    · have hle : ⟪w,u.val⟫ ≤ ⟪Y y,u.val⟫ :=
        hw.elim LT.lt.le (fun eq => by rw [eq])
      exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hz ha)
        (mul_le_mul_of_nonneg_left hle hb.le)).trans_eq he'
    · have hlt : ⟪w,u.val⟫ < ⟪Y y,u.val⟫ := hw.resolve_right hne
      exact (add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hlt hb)).trans_eq he'
  have hx' : x ∈ S := convexHull_min hm hc (body_subset_hull Y hx)
  exact hx'.resolve_left he.not_lt

theorem initial_of_supporting (hi : Immersed Y) (hc : Inside Y c)
    (hs : ∀ y, ∃ u, Embedding.Contact Y u y)
    (h : ∀ y u, Embedding.Contact Y u y → ∀ z, z ≠ y → ⟪Y z,u.val⟫ < ⟪Y y,u.val⟫)
    (hp : PositiveSecondForm Y) : InitialHypersurface Y := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hj : Function.Injective Y := by
    intro y z he
    obtain ⟨u,hu⟩ := hs y
    exact (by_contra fun hn => (h y u hu z (Ne.symm hn)).ne (by rw [he]))
  let s := Embedding.support Y
  let K := Approximation.body s
  have hk : IsCompact K := Approximation.compact_body s.continuous
  have hm (y) : Y y ∈ K := fun u => (Embedding.support_max Y u).2 (mem_range_self y)
  have he (u) : 0 < gap s c u ∧ ∃ y, ∀ x ∈ K, ⟪x,u.val⟫ = s u → Y y = x := by
    obtain ⟨y,hy⟩ := (Embedding.support_max Y u).1
    have hu : Embedding.Contact Y u y := fun z =>
      ((Embedding.support_max Y u).2 (mem_range_self z)).trans_eq hy.symm
    refine ⟨?_,y,fun _ hx heq => face_singleton (h y u hu) hx (heq.trans hy.symm)⟩
    simpa only [gap,s,Embedding.contact_value hu,inner_sub_left] using hc y u hu
  have hin : c ∈ interior K :=
    (Approximation.mem_interior_iff s.continuous).mpr fun u => (he u).1
  refine ⟨hj,hi,⟨K,hk,?_,⟨c,hin⟩,?_⟩,hp⟩
  · intro x hx y hy hne a b ha hb hab
    refine (Approximation.mem_interior_iff s.continuous).mpr ?_
    intro u
    rw [gap,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    apply sub_pos.mpr
    have he' : a * s u + b * s u = s u := by rw [← add_mul,hab,one_mul]
    rcases (hx u).eq_or_lt with heq | hlt
    · obtain ⟨z,hz⟩ := (he u).2
      have hlt : ⟪y,u.val⟫ < s u := (hy u).lt_of_ne fun hf =>
        hne ((hz x hx heq).symm.trans (hz y hy hf))
      exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left heq.le ha.le)
        (mul_lt_mul_of_pos_left hlt hb)).trans_eq he'
    · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
        (mul_le_mul_of_nonneg_left (hy u) hb.le)).trans_eq he'
  · apply Subset.antisymm
    · rintro _ ⟨y,rfl⟩
      obtain ⟨u,hu⟩ := hs y
      refine ⟨subset_closure (hm y),fun hh => ?_⟩
      have hg := (Approximation.mem_interior_iff s.continuous).mp hh u
      exact (sub_pos.mp hg).ne (Embedding.contact_value hu).symm
    · intro x hx
      have hz : x ∈ K := hk.isClosed.frontier_subset hx
      have hn := mt (Approximation.mem_interior_iff s.continuous (z := x)).mpr hx.2
      push Not at hn
      obtain ⟨u,hu⟩ := hn
      obtain ⟨y,hy⟩ := (he u).2
      exact ⟨y,hy x hz (le_antisymm (hz u) (sub_nonpos.mp hu))⟩

end ChristoffelMinkowski.Paper.ConvexOpen
