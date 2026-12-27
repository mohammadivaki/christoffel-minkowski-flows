module

public import ChristoffelMinkowski.InitialEmbedding
public import ChristoffelMinkowski.InitialSphere

/-!
# The hypotheses on the initial hypersurface

At a point with a supporting normal, the differential of an immersion
has the tangent hyperplane as its image. The positive principal radii
exclude two different points on the same supporting plane.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {X : C(Directions n, Ambient n)} {y u : Directions n}

/-- Strict convexity is expressed by the positive principal radii of
the support function. Every point of the embedding has a supporting plane. -/
structure StrictInitial (X : C(Directions n, Ambient n)) : Prop where
  injective : Function.Injective X
  immersion : Immersed X
  supporting : ∀ y, ∃ u, Embedding.Contact X u y
  radii : ∀ u, ∃ r, PrincipalRadii (Embedding.support X) u r

theorem immersed_tangent (hi : Immersed X) (ho : Embedding.Contact X u y)
    (w : Ambient n) (hw : ⟪u.val,w⟫ = 0) :
    ∃ c : ℝ → Directions n, c 0 = y ∧ HasDerivAt (fun r => X (c r)) w 0 := by
  obtain ⟨Z,hZ⟩ := hi
  let L := fderiv ℝ Z y.val
  have ht (v : Tangent y) : L v.val ∈ Tangent u := by
    obtain ⟨c,hc,hd⟩ := InitialSphere.tangent y v.val
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop)
    have h : HasFDerivAt Z L (c 0).val := by
      rw [hc]
      exact ((hZ y).2.1.differentiableAt (by simp)).hasFDerivAt
    have hh := (h.comp_hasDerivAt (f := fun r => (c r).val) 0 hd).inner ℝ
      (hasDerivAt_const _ u.val)
    have hm : IsLocalMax (fun r => ⟪Z (c r).val, u.val⟫) 0 := by
      refine Eventually.of_forall fun r => ?_
      dsimp only
      rw [hc, (hZ y).1, (hZ (c r)).1]
      exact ho (c r)
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm]
    simpa using hm.hasDerivAt_eq_zero hh
  let A : Tangent y →ₗ[ℝ] Tangent u :=
    (L.toLinearMap.comp (Tangent y).subtype).codRestrict (Tangent u) ht
  have hdim (a : Directions n) : Module.finrank ℝ (Tangent a) = n := by
    let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
    exact Submodule.finrank_orthogonal_span_singleton (n := n) (norm_ne_zero_iff.mp (by simp))
  have hs : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((hdim y).trans (hdim u).symm)).mp
    exact fun a b he => Subtype.ext ((hZ y).2.2 a.prop b.prop (congrArg Subtype.val he))
  obtain ⟨v,hv⟩ := hs ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
  obtain ⟨c,hc,hd⟩ := InitialSphere.tangent y v.val
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop)
  have he : HasFDerivAt Z L (c 0).val := by
    rw [hc]
    exact ((hZ y).2.1.differentiableAt (by simp)).hasFDerivAt
  have hv' : L v.val = w := congrArg Subtype.val hv
  refine ⟨c,hc,?_⟩
  rw [← hv']
  exact (he.comp_hasDerivAt (f := fun r => (c r).val) 0 hd).congr_of_eventuallyEq
    (Eventually.of_forall fun r => (hZ (c r)).1.symm)

theorem StrictInitial.width (h : StrictInitial X) (u : Directions n) :
    0 < Embedding.support X u + Embedding.support X (-u) := by
  have := directions_nonempty n
  let s := Embedding.support X
  have hx y : X y ∈ Approximation.body s := fun v =>
    (Embedding.support_max X v).2 (mem_range_self y)
  choose r hr using h.radii
  have hp : Prescribed 1 s (fun v => pk 1 (r v)) := fun v => ⟨_,hr v,rfl⟩
  by_contra! hle
  have he (y) : ⟪X y,u.val⟫ = s u := by
    have hh := hx y (-u)
    rw [coe_neg_sphere, inner_neg_right] at hh
    change s u + s (-u) ≤ 0 at hle
    exact le_antisymm (hx y u) (by linarith)
  have hn := h.injective (eq_of_supporting_plane hp (hx u) (hx (-u)) u (he u) (he (-u)))
  have hn' := congrArg (fun v : Directions n => ⟪u.val,v.val⟫) hn
  norm_num [inner_neg_right] at hn'

theorem StrictInitial.initial (h : StrictInitial X) (k : ℕ) : InitialEmbedding k X := by
  choose ν hν using h.supporting
  have ho : Embedding.Outward X ν :=
    ⟨hν, h.width, fun y => immersed_tangent h.immersion (hν y)⟩
  exact initial_of_embedding k h.injective h.immersion ho h.radii

theorem strict_sphere (n : ℕ) : StrictInitial (unitSphere n) :=
  ⟨Subtype.val_injective, (InitialSphere.initial n 1).smooth,
    fun y => ⟨y, InitialSphere.contact y⟩, fun y => ⟨_, InitialSphere.principal y⟩⟩

end ChristoffelMinkowski.Spherical
