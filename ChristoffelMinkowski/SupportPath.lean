module

public import ChristoffelMinkowski.OrbitLimit

/-!
# The support functions of a solution of (1.8)

We use the same path for the first variation in Section 4 and for the
limit in Section 6. The bodies are intersections of the supporting
half-spaces of the image of the embedding.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Approximation Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

structure SupportPath (A : SupportSpace E n k) (W : ℝ → Slice n) where
  x : ℝ → E
  path : ∀ t, 0 ≤ t → DifferentiableAt ℝ x t
  represented : ∀ t, 0 ≤ t → A.S (x t) = Embedding.support (W t).X
  inside : ∀ t : ℝ, 0 ≤ t → (interior (A.J (x t))).Nonempty

namespace SupportPath
variable (F : SupportPath A W)

def z (t : ℝ) : E := A.center (F.x t)
def orbit : Set E := F.z '' Ici 0

theorem mem_orbit {t : ℝ} (ht : 0 ≤ t) : F.z t ∈ F.orbit :=
  mem_image_of_mem _ ht

theorem original (t : ℝ) (ht : 0 ≤ t) :
    Support.IsSupport (A.J (F.x t)) (A.S (F.x t)) := by
  have : Nonempty (Directions n) := directions_nonempty _
  rw [SupportSpace.J, F.represented t ht]
  intro u
  obtain ⟨y, he⟩ := (Embedding.support_max (W t).X u).1
  refine ⟨⟨(W t).X y, fun v => (Embedding.support_max (W t).X v).2 (mem_range_self y), he⟩, ?_⟩
  rintro a ⟨v, hv, rfl⟩
  exact hv u

theorem center_support (t : ℝ) (ht : 0 ≤ t) :
    Support.IsSupport (A.J (F.z t)) (A.S (F.z t)) := by
  rw [z, A.centered, funext (A.center_apply (F.x t))]
  exact (F.original t ht).translate _

theorem centroid_zero {t : ℝ} (ht : 0 ≤ t) :
    centroid (A.J (F.z t)) = 0 := by
  rw [z, A.centered]
  exact centroid_sub_centroid (compact_body (A.S (F.x t)).continuous) (F.inside t ht)

theorem density {t : ℝ} (ht : 0 ≤ t) (h : SolvesAt k φ W t) : A.P (F.x t) = (W t).p := by
  apply DFunLike.coe_injective
  apply A.prescribed
  rw [F.represented t ht]
  exact h.density

theorem prescribed {t : ℝ} (ht : 0 ≤ t) (h : SolvesAt k φ W t) :
    Prescribed k (A.S (F.z t)) (A.P (F.z t)) := by
  have hp : A.P (F.z t) = (W t).p := (A.invariant _ _).trans (F.density ht h)
  rw [hp, z, funext (A.center_apply (F.x t)), F.represented t ht]
  exact h.density.translate _

theorem normal {t : ℝ} (ht : 0 ≤ t) (h : SolvesAt k φ W t) (y : Directions n) :
    (W t).D y = (multiplier (area n) k (A.P (F.x t)) (fun u => φ u.val) *
      φ ((W t).ν y).val ^ (-(1 : ℝ) / k) - curvatureSpeed k ((W t).κ y)) • ((W t).ν y).val := by
  rw [F.density ht h]
  exact h.motion y

theorem linearization {t : ℝ} (ht : 0 ≤ t) (h : SolvesAt k φ W t) :
    ∃ D, HasFDerivAt A.P D (F.x t) ∧ Nonempty (NewtonTensor A.S D) := by
  apply A.newton
  · rw [F.represented t ht]
    exact ⟨_, h.density⟩
  · obtain ⟨c, hc⟩ := F.inside t ht
    exact ⟨c, (mem_interior_iff (A.S _).continuous).mp hc⟩

theorem translated (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    TranslatedFlow (area n) k (fun u => φ u.val) A.S A.P F.x F.z := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  constructor
  · intro t ht
    have H := hw t ht
    obtain ⟨D, hD, ⟨N⟩⟩ := F.linearization ht H
    have hp : Prescribed k (Embedding.support (W t).X) (A.P (F.x t)) := by
      rw [F.density ht H]; exact H.density
    exact Embedding.flowAt_of_embedding hkn hφ H.regular H.outward hp H.radii
      (F.normal ht H) (F.path t ht) ht F.represented
      (A.homogeneous _) ⟨D, hD, N.symmetricVariation⟩
  · intro t _ a
    rw [z, SupportSpace.center, add_sub_cancel_left, ← map_smul, A.invariant]
  · intro t _
    rw [z, SupportSpace.center, add_sub_cancel_left, A.restrict]
    exact moment_pairing (area n) continuous_subtypeVal hφ.cont hd.moment _

end SupportPath
end ChristoffelMinkowski.Spherical
