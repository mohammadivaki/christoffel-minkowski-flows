module

public import ChristoffelMinkowski.SupportLift

/-!
# Interior points of a strictly convex hypersurface

Opposite supporting planes have positive distance. The midpoint of
two points of contact, one on each plane, belongs to the interior.
Indeed, a supporting plane through the midpoint would contain both
points, in contradiction to differentiability of the support function.
-/

public section
noncomputable section

open Set
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Continuation

open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}

theorem embedding_interior {X : C(Directions n, Ambient n)} {ν : Directions n → Directions n}
    {p : Directions n → ℝ} (ho : Embedding.Outward X ν)
    (hp : Prescribed k (Embedding.support X) p) :
    (interior (Approximation.body (Embedding.support X))).Nonempty := by
  have : Nonempty (Directions n) := directions_nonempty _
  let s := Embedding.support X
  have hm (y) : X y ∈ Approximation.body s := fun u =>
    (Embedding.support_max X u).2 (mem_range_self y)
  obtain ⟨v⟩ := directions_nonempty n
  obtain ⟨y, hy⟩ := (Embedding.support_max X v).1
  obtain ⟨z, hz⟩ := (Embedding.support_max X (-v)).1
  have hne : X y ≠ X z := by
    intro he
    have hw := ho.width v
    dsimp only at hy hz
    rw [← hy, ← hz, he, coe_neg_sphere, inner_neg_right, add_neg_cancel] at hw
    exact (lt_irrefl _ hw)
  refine ⟨(1 / 2 : ℝ) • (X y + X z),
    (Approximation.mem_interior_iff s.continuous).mpr ?_⟩
  intro u
  rw [Homotopy.gap, real_inner_smul_left, inner_add_left]
  by_contra! hbad
  have h₁ := hm y u
  have h₂ := hm z u
  exact hne (eq_of_supporting_plane hp (hm y) (hm z) u
    (by change _ = s u; linarith) (by change _ = s u; linarith))

theorem SolvesAt.interior (h : SolvesAt k φ W t) :
    (_root_.interior (body (W t))).Nonempty :=
  embedding_interior h.outward h.density

end ChristoffelMinkowski.Continuation
