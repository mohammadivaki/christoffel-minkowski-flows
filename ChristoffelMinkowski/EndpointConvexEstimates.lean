module

public import ChristoffelMinkowski.EndpointConvexBall
public import ChristoffelMinkowski.PaperFinite

/-!
# Tangent balls on a finite interval

Lemma 5.3 bounds F from below up to a finite endpoint. Together
with Proposition 3.1 this bounds the principal radii from above.
The upper curvature estimate of Lemma 5.2 bounds the radii from
below. The two radii used for the tangent balls are uniform in the
label and the time before the endpoint.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {T t m U B : ℝ} {P : Continuation.Bounds}

theorem Endpoint.estimates (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hT : 0 < T)
    (hw : SolvesOn k φ W 0 T) :
    ∃ (P : Continuation.Bounds) (m U B : ℝ), 0 < m ∧ 0 < U ∧ 0 < B ∧
      FiniteEstimates k φ P m U B W T := by
  have h := hw 0 ⟨le_rfl,hT⟩
  have hx : StrictInitial (W 0).X :=
    ⟨h.injective,h.smooth,fun y => ⟨_,h.outward.supporting y⟩,
      fun u => by obtain ⟨r,hr,_⟩ := h.density u; exact ⟨r,hr⟩⟩
  obtain ⟨P,m,U,B,hm,hU,hB,hf⟩ := finite_estimates hk hkn hd hx
  exact ⟨P,m,U,B,hm,hU,hB,hf T hT W rfl hw⟩

theorem Endpoint.normal_preimage (hw : SolvesAt k φ W t) (u : Directions n) :
    ∃ y, PrincipalRadii (Embedding.support (W t).X) u (fun i => ((W t).κ y i)⁻¹) := by
  have : Nonempty (Directions n) := ⟨u⟩
  obtain ⟨y,hy⟩ := (Embedding.support_max (W t).X u).1
  have hc : Embedding.Contact (W t).X u y := fun z =>
    ((Embedding.support_max (W t).X u).2 (mem_range_self z)).trans_eq hy.symm
  exact ⟨y,hw.outward.unique u y hc ▸ hw.radii y⟩

namespace FiniteEstimates

variable (h : FiniteEstimates k φ P m U B W T)
include h

theorem width_bounds (ht : t ∈ Ico 0 T) (u : Directions n) :
    Embedding.support (W t).X u + Embedding.support (W t).X (-u) ∈
      Icc (8 * P.δ) P.D := by
  have h₁ := h.support t ht u
  have h₂ := h.support t ht (-u)
  rw [coe_neg_sphere,inner_neg_right] at h₂
  constructor
  · linarith only [h₁.1,h₂.1]
  · linarith only [h₁.2,h₂.2]

theorem enclosing_balls (hk : 0 < k) (hkn : k ≤ n) (hT : 0 < T) (hB : 0 < B)
    (hw : SolvesOn k φ W 0 T) :
    ∃ R > 0, ∀ t ∈ Ico 0 T, ∀ y, Endpoint.Enclosed (W t).X y ((W t).ν y) R := by
  obtain ⟨c,hc,hl,_⟩ := h.compact_cone hkn hB hT hk hw
  let R := max (P.D/2) (P.ε*c)⁻¹
  have hp := mul_pos P.eps_pos hc
  refine ⟨R,(inv_pos.mpr hp).trans_le (le_max_right _ _),?_⟩
  intro t ht y
  have : Nonempty (Directions n) := ⟨y⟩
  have hr (u) : ∃ r, PrincipalRadii (Embedding.support (W t).X) u r ∧ ∀ i, r i ≤ R := by
    obtain ⟨z,hz⟩ := Endpoint.normal_preimage (hw t ht) u
    have hκ (i) := inv_pos.mp (((hw t ht).radii z).1 i)
    have hq := curvatureSpeed_comparison hk hkn hκ P.eps_pos (h.pinching t ht z)
    refine ⟨_,hz,fun i => (inv_anti₀ hp ?_).trans (le_max_right _ _)⟩
    exact (mul_le_mul_of_nonneg_left (hl t ht z) P.eps_pos.le).trans (hq i).1
  have hwid (u) : Embedding.support (W t).X u + Embedding.support (W t).X (-u) ≤ 2 * R :=
    (h.width_bounds ht u).2.trans (by linarith [show P.D/2 ≤ R from le_max_left _ _])
  have hm (z v) : ⟪(W t).X z,v.val⟫ ≤ Embedding.support (W t).X v :=
    (Embedding.support_max (W t).X v).2 (mem_range_self z)
  intro z v
  exact (hm z v).trans (Endpoint.tangent_ball hr (hwid _) (hm y)
    (Embedding.contact_value ((hw t ht).outward.supporting y)).symm v)

theorem interior_radii (hkn : k ≤ n) (hU : 0 < U) (hw : SolvesOn k φ W 0 T) :
    ∃ ρ > 0, ∀ t ∈ Ico 0 T,
      (∀ u, ∃ r, PrincipalRadii (Embedding.support (W t).X) u r ∧ ∀ i, ρ ≤ r i) ∧
      (∀ u, 2 * ρ ≤ Embedding.support (W t).X u + Embedding.support (W t).X (-u)) := by
  let ρ := min (4*P.δ) (curvatureFactor P n k * U)⁻¹
  have hp := mul_pos (curvatureFactor_pos hkn P) hU
  refine ⟨ρ,lt_min (mul_pos (by norm_num) P.radius_pos) (inv_pos.mpr hp),?_⟩
  intro t ht
  constructor
  · intro u
    obtain ⟨y,hy⟩ := Endpoint.normal_preimage (hw t ht) u
    exact ⟨_,hy,fun i => (min_le_right _ _).trans
      (inv_anti₀ (inv_pos.mp (((hw t ht).radii y).1 i)) ((h.upper t ht y).2 i))⟩
  · intro u
    exact le_trans (by linarith [show ρ ≤ 4*P.δ from min_le_left _ _]) (h.width_bounds ht u).1

end FiniteEstimates
end ChristoffelMinkowski.Spherical
