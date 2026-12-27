module

public import ChristoffelMinkowski.FamilyEstimates

/-!
# Conservation and pinching before continuation

All intervals start with the same embedding. The two integral estimates
of Lemma 4.1 on these intervals have the same initial constants.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {Z : Slice n} {A : SupportSpace E n k} {T t : ℝ}

/-- The smooth support functions of a solution on a finite interval. -/
structure FiniteSupports (A : SupportSpace E n k) (W : ℝ → Slice n) (T : ℝ) where
  x : ℝ → E
  path : ∀ t ∈ Ico 0 T, DifferentiableAt ℝ x t
  represented : ∀ t ∈ Ico 0 T, A.S (x t) = Embedding.support (W t).X
  inside : ∀ t ∈ Ico 0 T, (interior (A.J (x t))).Nonempty
  smooth : ∀ t ∈ Ico 0 T, ∀ u : Directions n,
    ContDiffAt ℝ ∞ (extend (A.S (A.center (x t)))) u.val

namespace FiniteSupports
variable (F : FiniteSupports A W T)

def slice (ht : t ∈ Ico 0 T) : SupportPath A (fun _ => W t) :=
  ⟨fun _ => F.x t, fun _ _ => differentiableAt_const _, fun _ _ => F.represented t ht,
    fun _ _ => F.inside t ht⟩

theorem density (ht : t ∈ Ico 0 T) (h : SolvesAt k φ W t) : A.P (F.x t) = (W t).p := by
  apply DFunLike.coe_injective
  apply A.prescribed
  rw [F.represented t ht]
  exact h.density

theorem flow (hkn : k ≤ n) (hφ : Positive (fun u : Directions n => φ u.val))
    (ht : t ∈ Ico 0 T) (h : SolvesAt k φ W t) :
    FlowAt (area n) k (fun u => φ u.val) A.S A.P F.x t := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hp : Positive (A.P (F.x t)) := by
    rw [F.density ht h]
    refine ⟨(W t).p.continuous, fun u => ?_⟩
    obtain ⟨r, hr, he⟩ := h.density u
    exact he ▸ pk_pos hkn hr.1
  have hs : Prescribed k (Embedding.support (W t).X) (A.P (F.x t)) := by
    rw [F.density ht h]; exact h.density
  have hd := Embedding.support_flow (k := k) h.regular hp hφ h.outward.unique fun y => by
    rw [Embedding.normal_velocity_eq hkn hs (h.radii y), F.density ht h]
    exact h.motion y
  have hx := (F.path t ht).hasDerivAt
  have hS : HasDerivWithinAt (fun r => Embedding.support (W r).X)
      (A.S (deriv F.x t)) (Ici 0) t := by
    apply (A.S.hasFDerivAt.comp_hasDerivAt t hx).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with r hr hr'
      exact (F.represented r ⟨hr, hr'⟩).symm
    · exact (F.represented t ht).symm
  have heq := (uniqueDiffOn_Ici 0 t ht.1).eq_deriv _ hS hd.hasDerivWithinAt
  obtain ⟨c, hc⟩ := F.inside t ht
  obtain ⟨D, hD, ⟨N⟩⟩ := A.newton (F.x t) (by rw [F.represented t ht]; exact ⟨_, h.density⟩)
    ⟨c, (Approximation.mem_interior_iff (A.S _).continuous).mp hc⟩
  exact ⟨hp, ⟨_, hx, fun u => DFunLike.congr_fun heq u⟩, A.homogeneous _,
    D, hD, N.symmetricVariation⟩

theorem integrals (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (h₀ : W 0 = Z) (hw : SolvesOn k φ W 0 T)
    (ht : t ∈ Ico 0 T) :
    pairing (area n) (A.S (A.center (F.x t))) (W t).p =
      pairing (area n) (Embedding.support Z.X) Z.p ∧
    pairing (area n) (A.S (A.center (F.x t))) (fun u => φ u.val) ≤
      pairing (area n) (Embedding.support Z.X) (fun u => φ u.val) := by
  have : Nonempty (Directions n) := directions_nonempty _
  let f := fun u : Directions n => φ u.val
  have hf : Positive f :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  have hzero : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have h r hr := F.flow hkn hf hr (hw r hr)
  have he : A.S (F.x 0) = Embedding.support Z.X := by rw [F.represented 0 hzero, h₀]
  have hp : A.P (F.x 0) = Z.p := by rw [F.density hzero (hw 0 hzero), h₀]
  rw [← he, ← hp, ← F.density ht (hw t ht)]
  constructor
  · have hh : ∀ a : ℝ, A.P (F.x t + a • (A.center (F.x t) - F.x t)) = A.P (F.x t) := by
      intro a
      rw [SupportSpace.center, add_sub_cancel_left, ← map_smul, A.invariant]
    rw [pairing_translate (area n) (A.P (F.x t)).continuous ((h t ht).density_moment hk hh)]
    let g := fun r => pairing (area n) (A.S (F.x r)) (A.P (F.x r))
    have hg (r : ℝ) (hr : r ∈ Ico 0 T) : HasDerivWithinAt g 0 (Ico 0 T) r :=
      (lemma_4_1 hk hf (h r hr)).1.hasDerivWithinAt
    have hc := (convex_Ico (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) (C := 0) hg (fun _ _ => le_of_eq norm_zero) hzero ht
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hc
  · have hm : pairing (area n) (A.S (A.center (F.x t) - F.x t)) f = 0 := by
      rw [SupportSpace.center, add_sub_cancel_left, A.restrict]
      exact moment_pairing (area n) continuous_subtypeVal hf.cont hd.moment _
    rw [pairing_translate (area n) hf.cont hm]
    have ha : AntitoneOn (fun r => pairing (area n) (A.S (F.x r)) f) (Ico 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => rate (area n) k (A.P (F.x r)) f)
        (convex_Ico _ _) (fun r hr => ((h r hr).energy_deriv hf).continuousAt.continuousWithinAt)
        (fun r hr => ((h r (interior_subset hr)).energy_deriv hf).hasDerivWithinAt)
        (fun r hr => (lemma_4_1 hk hf (h r (interior_subset hr))).2.2.1)
    exact ha hzero ht ht.1


theorem ordered (ht : t ∈ Ico 0 T) (h : SolvesAt k φ W t) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧
      (∀ u, A.S (A.center (F.x t)) u = B.s u.val) ∧
      ∀ u, (W t).p u = pk k (B.radii u) := by
  let G := F.slice ht
  have hp : Prescribed k (A.S (A.center (F.x t))) (W t).p := by
    rw [funext (A.center_apply _), F.represented t ht]
    exact h.density.translate _
  have hpos (u : Directions n) : 0 < A.S (A.center (F.x t)) u := by
    have hw : 0 < Support.width (A.S (A.center (F.x t))) u := by
      rw [Support.width, A.center_apply, A.center_apply, coe_neg_sphere, inner_neg_right,
        F.represented t ht]
      linarith [h.outward.width u]
    exact (div_pos hw (show (0 : ℝ) < n + 2 by positivity)).trans_le
      (centroid_support_bounds (Approximation.compact_body (A.S _).continuous)
        (Approximation.convex_body _) (G.inside_center (t := 0) le_rfl)
        (G.centroid_zero le_rfl) (G.center_support 0 le_rfl) u).1
  choose r hr he using hp
  let B : WeakLimit.Support (Ambient n) n := {
    s := extend (A.S (A.center (F.x t)))
    smooth := F.smooth t ht
    positive := fun u => by rw [extend_dir]; exact hpos u
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by simp only [extend_dir]; exact ((hr u).reorder (Tuple.sort _)).2 }
  exact ⟨B, fun u i => (hr u).1 _, fun u => (extend_dir _ _).symm,
    fun u => (he u).symm.trans (pk_perm k (r u) (Tuple.sort _)).symm⟩

end FiniteSupports

theorem pinched_iff {B : WeakLimit.Support (Ambient n) n} (hs : B.Strict)
    (h : SolvesAt k φ W t) {c : Ambient n}
    (he : ∀ u : Directions n, Embedding.support (W t).X u - ⟪c, u.val⟫ = B.s u.val)
    {ε : ℝ} :
    Pinched B ε ↔ ∀ y i, ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i := by
  have : Nonempty (Directions n) := directions_nonempty _
  have perm (y) : ∃ σ : Equiv.Perm (Fin n), ∀ i, (W t).κ y i =
      (B.radii ((W t).ν y) (σ i))⁻¹ := by
    have hr := (h.radii y).translate c
    rw [funext he] at hr
    obtain ⟨σ, hσ⟩ := hr.permutation ⟨hs _, B.principal _⟩
    exact ⟨σ, fun i => by rw [← hσ i, inv_inv]⟩
  have hr (y) :
      (∀ i, ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i) ↔
      ∀ i, ε * (∑ j, (B.radii ((W t).ν y) j)⁻¹) ≤ (B.radii ((W t).ν y) i)⁻¹ := by
    obtain ⟨σ, hσ⟩ := perm y
    simp_rw [hσ]
    rw [Equiv.sum_comp σ (fun j => (B.radii ((W t).ν y) j)⁻¹)]
    constructor
    · intro hp i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact hp j
    · exact fun hp i => hp _
  constructor
  · exact fun hp y => (hr y).mpr (hp _)
  · intro hp u
    obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X u).1
    have hc : Embedding.Contact (W t).X u y := fun v =>
      ((Embedding.support_max _ u).2 (mem_range_self v)).trans_eq hy.symm
    rw [← h.outward.unique u y hc]
    exact (hr y).mp (hp y)

end ChristoffelMinkowski.Spherical
