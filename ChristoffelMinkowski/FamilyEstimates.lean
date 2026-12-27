module

public import ChristoffelMinkowski.PinchingBound
public import ChristoffelMinkowski.MixedComparison
public import ChristoffelMinkowski.Continuation

/-!
# The estimates of Sections 3, 4 and 6 on the same family

We pass between the principal curvatures at a point of the embedding and
the ordered radii at its normal. The two orderings can be different.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

def Pinched (B : WeakLimit.Support (Ambient n) n) (ε : ℝ) : Prop :=
  ∀ u i, ε * (∑ j, (B.radii u j)⁻¹) ≤ (B.radii u i)⁻¹

/-- Width comparison for pinched hypersurfaces in Lemma 4.2. -/
def WidthBound (n : ℕ) : Prop :=
  ∀ ε > 0, ∃ C > 0, ∀ B : WeakLimit.Support (Ambient n) n, B.Strict → Pinched B ε →
    ∀ u v, Support.width (fun w => B.s w.val) u ≤ C * Support.width (fun w => B.s w.val) v

/-- The estimate along one solution also covers curves when separate
bounds for the diameter and inradius are known. -/
def Widths (B : ℝ → WeakLimit.Support (Ambient n) n) : Prop :=
  ∀ ε > 0, (∀ t, 0 ≤ t → Pinched (B t) ε) → ∃ C > 0, ∀ t, 0 ≤ t → ∀ u v,
    Support.width (fun w => (B t).s w.val) u ≤ C * Support.width (fun w => (B t).s w.val) v

/-- Translating the support function preserves the principal radii in
the same principal frame. -/
theorem PrincipalRadii.translate {s : Directions n → ℝ} {u : Directions n} {r : Fin n → ℝ}
    (h : PrincipalRadii s u r) (c : Ambient n) :
    PrincipalRadii (fun w => s w - ⟪c, w.val⟫) u r := by
  obtain ⟨hp, e, he⟩ := h
  refine ⟨hp, e, fun v hv => ?_⟩
  simpa only [Homotopy.interpolate_one, sub_self, zero_add, one_mul] using!
    Homotopy.radius_interpolate u v hv (τ := 1) c (he v hv)

theorem PrincipalRadii.permutation {s : Directions n → ℝ} {u : Directions n}
    {r R : Fin n → ℝ} (hr : PrincipalRadii s u r) (hR : PrincipalRadii s u R) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, r i = R (σ i) := by
  have hm : ∀ w, s w - s w ≤ s u - s u := by simp
  refine ⟨(Tuple.sort r).symm.trans (Tuple.sort R), fun i => ?_⟩
  obtain ⟨j, rfl⟩ := (Tuple.sort r).surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact le_antisymm (by simpa using hr.compare hR hm j) (by simpa using hR.compare hr hm j)

namespace SupportPath
variable {F : SupportPath A W} {B : ℝ → WeakLimit.Support (Ambient n) n}

structure Represents (F : SupportPath A W) (B : ℝ → WeakLimit.Support (Ambient n) n) : Prop where
  values : ∀ t, 0 ≤ t → (B t).s = extend (A.S (F.z t))
  strict : ∀ t, 0 ≤ t → (B t).Strict
  density : ∀ t, 0 ≤ t → ∀ u, A.P (F.z t) u = pk k ((B t).radii u)

namespace Represents
variable (G : F.Represents B)
include G

theorem val {t : ℝ} (ht : 0 ≤ t) (u : Directions n) : A.S (F.z t) u = (B t).s u.val := by
  rw [G.values t ht, extend_dir]

theorem principal {t : ℝ} (ht : 0 ≤ t) (u : Directions n) :
    PrincipalRadii (A.S (F.z t)) u ((B t).radii u) := by
  rw [funext (G.val ht)]
  exact ⟨G.strict t ht u, (B t).principal u⟩

theorem permutation {t : ℝ} (ht : 0 ≤ t) (h : SolvesAt k φ W t) (y : Directions n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, (W t).κ y i =
      ((B t).radii ((W t).ν y) (σ i))⁻¹ := by
  have hr := (h.radii y).translate (centroid (A.J (F.x t)))
  rw [← F.represented t ht, ← funext (A.center_apply (F.x t))] at hr
  obtain ⟨σ, he⟩ := hr.permutation (G.principal ht _)
  exact ⟨σ, fun i => by rw [← he i, inv_inv]⟩

theorem support_and_multiplier (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (hN : GuanMa.NewtonData n) (hwid : Widths B)
    {ε : ℝ} (hε : 0 < ε) (hpin : ∀ t, 0 ≤ t → Pinched (B t) ε) :
    ∃ a b m M : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      closedBall 0 a ⊆ A.J (F.z t) ∧ A.J (F.z t) ⊆ closedBall 0 b ∧
      (∀ u, A.S (F.z t) u ∈ Icc a b) ∧
        multiplier (area n) k (A.P (F.x t)) (fun u => φ u.val) ∈ Icc m M := by
  obtain ⟨C, hC, hc⟩ := hwid ε hε hpin
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  let g : TranslatedFlow.CenteredBodies n k (fun t => A.J (F.z t))
      (fun t => A.S (F.z t)) (fun t => A.P (F.z t)) C := {
    B := B
    compact := fun t _ => Approximation.compact_body (A.S _).continuous
    convex := fun t _ => Approximation.convex_body _
    inside := fun t ht => F.inside_center ht
    center := fun t ht => F.centroid_zero ht
    support := fun t ht => F.center_support t ht
    values := fun t ht => G.val ht
    density := G.density
    strict := G.strict
    width_pos := hC
    widths := fun t ht => by
      rw [funext (G.val ht)]
      exact hc t ht }
  exact (F.translated hkn hd hw).support_multiplier_bounds_of_newton
    hk hkn hφ hN g hε hpin

end Represents
end SupportPath
end ChristoffelMinkowski.Spherical
