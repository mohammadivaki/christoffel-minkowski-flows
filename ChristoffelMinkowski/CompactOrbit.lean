module

public import ChristoffelMinkowski.SupportPath

/-!
# From a priori estimates to the compact family in Section 6
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.SupportPath
open Approximation Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}
    (F : SupportPath A W)

/-- Compactness, centroid continuity and strict convexity at the limit
follow from the bounds at the times of the solution. -/
def toGlobalFlow (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (H : A.Bounds F.orbit)
    (hafj : AFJ n k) : GlobalFlow E k φ := by
  let hb := H.family ⟨_, F.mem_orbit (le_refl 0)⟩
  let B := Classical.choose hb
  have hB := Classical.choose_spec hb
  have hf (y : E) (hy : y ∈ closure F.orbit) :=
    A.of_strict (hB y hy).1 (hB y hy).2
  exact {
    S := A.S
    P := A.P
    x := F.x
    z := F.z
    J := A.J
    X := fun t => (W t).X
    D := fun t => (W t).D
    ν := fun t => (W t).ν
    κ := fun t => (W t).κ
    regular := fun t ht => (hw t ht).regular
    outward := fun t ht => (hw t ht).outward
    radii := fun t ht => (hw t ht).radii
    normal := fun t ht => F.normal ht (hw t ht)
    path := F.path
    represented := F.represented
    scale := fun _ _ => A.homogeneous _
    linearization := fun t ht => F.linearization ht (hw t ht)
    invariant := A.invariant_of_linear
    original := fun t ht => ⟨compact_body (A.S _).continuous, F.inside t ht, F.original t ht⟩
    centered := fun t _ => A.centered _
    K := closure F.orbit
    closure_eq := rfl
    compact := A.compact_of_bounds H.openSet H.contains H.smooth H.bound
    continuous := A.continuous.continuousOn
    centroid_continuous := fun y hy =>
      ((continuousAt_centroid (A.S y) (hf y hy).1).comp A.S.continuous.continuousAt).continuousWithinAt
    bodies := fun y hy => ⟨compact_body (A.S y).continuous, (hf y hy).1, (hf y hy).2.1⟩
    faithful := A.injective.injOn
    afj := by
      intro y hy w hw' he
      obtain ⟨c, hc⟩ := hafj (B y) (B w) (hB y hy).2 (hB w hw').2 (fun u =>
        ((hf y hy).2.2 u).symm.trans ((DFunLike.congr_fun he u).trans ((hf w hw').2.2 u)))
      refine ⟨c, ?_⟩
      have ht : ∀ u : Directions n, A.S w u = A.S y u - ⟪-c, u.val⟫ := by
        intro u
        have h := hc u
        rw [(hB w hw').1, (hB y hy).1, extend_dir, extend_dir] at h
        rw [h, inner_neg_left, sub_neg_eq_add]
      simpa only [SupportSpace.J, sub_neg_eq_add] using body_translate ht
    B := B
    values := fun y hy u => by rw [show (B y).s = _ from (hB y hy).1, extend_dir]
    density := fun y hy => (hf y hy).2.2
    strict := fun y hy => (hB y hy).2 }

theorem global_values (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (H : A.Bounds F.orbit)
    (hafj : AFJ n k) (y : E) (hy : y ∈ closure F.orbit) :
    ((F.toGlobalFlow hw H hafj).B y).s = extend (A.S y) :=
  (Classical.choose_spec (H.family ⟨_, F.mem_orbit (le_refl 0)⟩) y hy).1

end ChristoffelMinkowski.Spherical.SupportPath
