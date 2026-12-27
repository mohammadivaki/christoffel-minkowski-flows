module

public import ChristoffelMinkowski.SupportPath
public import ChristoffelMinkowski.CentroidInclusion
public import ChristoffelMinkowski.Pinching
public import ChristoffelMinkowski.LowerSpeed

/-!
# The translated supports and their ordered principal radii

At each time we translate the support function by the centroid. We use
the strict positivity of the width and the centroid inequality to place
the origin in the interior. This step precedes the uniform estimates.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Approximation Continuation
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

namespace SupportPath
variable (F : SupportPath A W)

theorem inside_center {t : ℝ} (ht : 0 ≤ t) : (interior (A.J (F.z t))).Nonempty := by
  rw [z, A.centered]
  change (interior ((Homeomorph.subRight (centroid (A.J (F.x t)))) '' A.J (F.x t))).Nonempty
  rw [← Homeomorph.image_interior]
  exact (F.inside t ht).image _

theorem positive {t : ℝ} (ht : 0 ≤ t) (h : SolvesAt k φ W t) (u : Directions n) :
    0 < A.S (F.z t) u := by
  have hw : 0 < Support.width (A.S (F.z t)) u := by
    rw [Support.width, z, A.center_apply, A.center_apply, coe_neg_sphere, inner_neg_right,
      F.represented t ht]
    linarith [h.outward.width u]
  exact (div_pos hw (show (0 : ℝ) < n + 2 by positivity)).trans_le
    (centroid_support_bounds (compact_body (A.S _).continuous) (convex_body _)
      (F.inside_center ht) (F.centroid_zero ht) (F.center_support t ht) u).1

theorem smooth_supports (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (hs : ∀ t, 0 ≤ t → ∀ u : Directions n, ContDiffAt ℝ ∞ (extend (A.S (F.z t))) u.val) :
    ∃ B : ℝ → WeakLimit.Support (Ambient n) n, ∀ t, 0 ≤ t →
      (B t).s = extend (A.S (F.z t)) ∧ (B t).Strict ∧
        ∀ u, A.P (F.z t) u = pk k ((B t).radii u) := by
  have h (t : ℝ) (ht : 0 ≤ t) :
      ∃ B : WeakLimit.Support (Ambient n) n, B.s = extend (A.S (F.z t)) ∧ B.Strict ∧
        ∀ u, A.P (F.z t) u = pk k (B.radii u) := by
    choose r hr he using F.prescribed ht (hw t ht)
    let B : WeakLimit.Support (Ambient n) n := {
      s := extend (A.S (F.z t))
      smooth := hs t ht
      positive := fun u => by rw [extend_dir]; exact F.positive ht (hw t ht) u
      radii := fun u => r u ∘ Tuple.sort (r u)
      ordered := fun u => Tuple.monotone_sort _
      principal := fun u => by simp only [extend_dir]; exact ((hr u).reorder (Tuple.sort _)).2 }
    exact ⟨B, rfl, fun u i => (hr u).1 _, fun u =>
      (he u).symm.trans (pk_perm k (r u) (Tuple.sort _)).symm⟩
  choose B hB using fun t => h (max 0 t) (le_max_left _ _)
  exact ⟨B, fun t ht => by simpa only [max_eq_right ht] using hB t⟩

end SupportPath
end ChristoffelMinkowski.Spherical
