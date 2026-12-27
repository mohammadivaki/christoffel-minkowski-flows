module

public import ChristoffelMinkowski.Orbit

/-!
# Strict convexity on the closure of the centered orbit

The lower bounds for the support and the radii pass to the limit.
We identify the radii by taking limits of the quadratic forms on the
tangent spaces. No global choice of a principal frame is needed.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical

open Approximation Continuation
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n}

namespace SupportSpace
variable (A : SupportSpace E n k) {Y : Set E} {U : Set (Ambient n)} {M : ℕ → ℝ}

/-- The bounds from Lemmas 4.2, 6.4 and 6.5 at the times of the flow. -/
structure Bounds (Y : Set E) where
  U : Set (Ambient n)
  M : ℕ → ℝ
  openSet : IsOpen U
  contains : sphere (0 : Ambient n) 1 ⊆ U
  smooth : ∀ y ∈ Y, ContDiffOn ℝ ∞ (extend (A.S y)) U
  bound : ∀ m y, y ∈ Y → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (extend (A.S y)) w‖ ≤ M m
  a : ℝ
  c : ℝ
  ha : 0 < a
  hc : 0 < c
  lower : ∀ y ∈ Y, ∀ u, a ≤ A.S y u
  radii : ∀ y ∈ Y, ∀ u, ∃ r, PrincipalRadii (A.S y) u r ∧ ∀ i, c ≤ r i

namespace Bounds
variable {A} (H : A.Bounds Y)
include H

theorem at_time (y : E) (hy : y ∈ Y) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = extend (A.S y) ∧
      ∀ u i, H.c ≤ B.radii u i := by
  choose r hr hlow using H.radii y hy
  let B : WeakLimit.Support (Ambient n) n := {
    s := extend (A.S y)
    smooth := fun u => (H.smooth y hy).contDiffAt (H.openSet.mem_nhds (H.contains u.prop))
    positive := fun u => by rw [extend_dir]; exact H.ha.trans_le (H.lower y hy u)
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by
      simp only [extend_dir]
      exact ((hr u).reorder (Tuple.sort _)).2 }
  exact ⟨B, rfl, fun u i => hlow u _⟩

theorem limit_support (y : E) (hy : y ∈ closure Y) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.s = extend (A.S y) ∧ B.Strict := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose B hB hlow using fun i => H.at_time (x i) (hx i)
  obtain ⟨K, hK, hs, hku⟩ := exists_compact_between (isCompact_sphere _ _) H.openSet H.contains
  have hd := (A.closure_bounds H.openSet hK hku H.smooth H.bound y hy).1
  obtain ⟨σ, g, hσ, hg, hlim⟩ := Compactness.sphere_subseq
    (f := fun i => extend (A.S (x i))) H.openSet H.contains
    (fun i => H.smooth _ (hx i)) (fun m i => H.bound m _ (hx i))
  have hg' (u : Directions n) : extend (A.S y) u.val = g u.val :=
    tendsto_nhds_unique
      ((A.extend_continuous u.val).continuousAt.tendsto.comp (ht.comp hσ.tendsto_atTop))
      (WeakLimit.SmoothLimit.pointwise (ψ := fun i => extend (A.S (x (σ i)))) hlim u)
  have he : WeakLimit.SmoothLimit (fun j => (B (σ j)).s) g := by
    simp_rw [hB]
    exact hlim
  choose q b hq hrq hp using fun u : Directions n =>
    WeakLimit.limit_at_normal (fun j => B (σ j)) he u (hg _ u.prop)
  let D : WeakLimit.Support (Ambient n) n := {
    s := extend (A.S y)
    smooth := fun u => hd.contDiffAt (isOpen_interior.mem_nhds (hs u.prop))
    positive := fun u => by
      rw [hg']
      apply H.ha.trans_le
      apply ge_of_tendsto (he.pointwise u)
      exact Eventually.of_forall fun i => by
        rw [hB, extend_dir]
        exact H.lower _ (hx _) u
    radii := q
    ordered := hq
    principal := fun u => by
      rw [show (fun v : Directions n => extend (A.S y) v.val) = (fun v => g v.val)
        from funext hg']
      exact ⟨b u, hp u⟩ }
  exact ⟨D, rfl, fun u i => H.hc.trans_le
    (ge_of_tendsto ((tendsto_pi_nhds.mp (hrq u)) i)
      (Eventually.of_forall fun j => hlow (σ j) u i))⟩

theorem family (hY : Y.Nonempty) :
    ∃ B : E → WeakLimit.Support (Ambient n) n, ∀ y ∈ closure Y,
      (B y).s = extend (A.S y) ∧ (B y).Strict := by
  classical
  obtain ⟨x, hx⟩ := hY
  choose B hB using fun y : closure Y => H.limit_support y y.prop
  let f (y : E) : closure Y := if hy : y ∈ closure Y then ⟨y, hy⟩ else ⟨x, subset_closure hx⟩
  refine ⟨B ∘ f, fun y hy => ?_⟩
  simpa only [Function.comp_apply, f, dite_eq_left hy] using hB ⟨y, hy⟩

end Bounds

theorem of_strict {y : E} {B : WeakLimit.Support (Ambient n) n}
    (hv : B.s = extend (A.S y)) (hs : B.Strict) :
    (interior (A.J y)).Nonempty ∧ Support.IsSupport (A.J y) (A.S y) ∧
      ∀ u, A.P y u = pk k (B.radii u) := by
  have he : ⇑(A.S y) = fun u : Directions n => B.s u.val := by ext u; rw [hv, extend_dir]
  have hp : Prescribed k (A.S y) (fun u => pk k (B.radii u)) := by
    rw [he]
    exact fun u => ⟨_, ⟨hs u, B.principal u⟩, rfl⟩
  refine ⟨⟨0, (mem_interior_iff (A.S y).continuous).mpr ?_⟩, ?_,
    fun u => congrFun (A.prescribed _ _ hp) u⟩
  · intro u
    simp only [Homotopy.gap, inner_zero_left, sub_zero, he]
    exact B.positive u
  · rw [J, he]
    apply isSupport_of_radius (fun u => (B.smooth u).differentiableAt (by simp)) B.positive
    intro u v ho
    obtain ⟨r, hr, h⟩ := B.strict_hessian hs u v ho
    exact ⟨r, hr.le, h⟩

end SupportSpace
end ChristoffelMinkowski.Spherical
