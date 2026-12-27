module

public import ChristoffelMinkowski.PrincipalLimit
public import ChristoffelMinkowski.LimitReductions

/-!
# Compactness in the proof of Corollary 1.2

The estimates concern the support functions after a choice of origin
and smooth extension. We deduce the subsequence used in Section 7, including
the convergence of the ordered principal radii in every normal direction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.WeakLimit
open Homotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n k : ℕ} {φ : E → ℝ}

/-- The uniform bounds in Section 7, including a uniform interior ball
after translation. The representatives B have the same principal radii as A.
The bounds on the ambient extensions hold on a common neighborhood. -/
def UniformEstimates [MeasurableSpace E] (μ : Measure (Sphere E)) (n k : ℕ) (φ : E → ℝ) : Prop :=
  ∀ ψ : ℕ → E → ℝ, (∀ j, StrictData μ k (ψ j)) → SmoothLimit ψ φ →
    ∀ A : ℕ → Support E n, (∀ j, (A j).Strict ∧ (A j).Solves k (ψ j)) →
      ∃ (B : ℕ → Support E n) (U : Set E) (c : ℝ) (M : ℕ → ℝ),
        (∀ j, (B j).radii = (A j).radii) ∧ IsOpen U ∧ sphere (0 : E) 1 ⊆ U ∧
        0 < c ∧ (∀ j, ∀ u : Sphere E, c ≤ (B j).s u.val) ∧
        (∀ j, ContDiffOn ℝ ∞ (B j).s U) ∧
        ∀ m j, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (B j).s x‖ ≤ M m

theorem UniformEstimates.precompact [MeasurableSpace E] {μ : Measure (Sphere E)}
    (h : UniformEstimates μ n k φ) : Precompact μ n k φ := by
  intro ψ hs hlim A hA
  obtain ⟨B, U, c, M, hr, hu, hsu, hc, hlow, hd, hb⟩ := h ψ hs hlim A hA
  obtain ⟨σ, g, hσ, hg, ht⟩ := Compactness.sphere_subseq (f := fun j => (B j).s) hu hsu hd hb
  have he : SmoothLimit (fun j => (B (σ j)).s) g := ht
  choose q b hq hrq hp using fun u : Sphere E =>
    limit_at_normal (fun j => B (σ j)) he u (hg _ u.prop)
  let S : Support E n := {
    s := g
    smooth := fun u => hg _ u.prop
    positive := fun u => hc.trans_le (ge_of_tendsto (he.pointwise u)
      (Eventually.of_forall fun j => hlow (σ j) u))
    radii := q
    ordered := hq
    principal := fun u => ⟨b u, hp u⟩ }
  refine ⟨S, σ, hσ, fun u => ?_⟩
  exact (hrq u).congr (fun j => congrFun (hr (σ j)) u)

end ChristoffelMinkowski.WeakLimit

namespace ChristoffelMinkowski.Spherical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {φ : Ambient n → ℝ}

/-- Corollary 1.2 under the geometric and analytic inputs of the paper.
The output includes the body with this support function, its strict support
Hessian and the equation with the prescribed right hand side. -/
theorem corollary_1_2_of_estimates (hk : 0 < k) (hkn : k < n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r)
    (hmin : Approximation.InteriorMinimizers (area n) k (Approximation.root k φ))
    (hcont : Approximation.EntropyContinuity (area n) k (Approximation.root k φ))
    (hflow : ∀ ψ : Ambient n → ℝ, WeakLimit.StrictData (area n) k ψ →
      Nonempty (GlobalFlow E k ψ))
    (hest : WeakLimit.UniformEstimates (area n) n k φ) (hrank : WeakLimit.FullRank n k φ) :
    ∃ (B : WeakLimit.Support (Ambient n) n) (K : Set (Ambient n)),
      IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ Support.IsSupport K (fun u => B.s u.val) ∧
      B.Strict ∧ Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  obtain ⟨B, hs, he⟩ :=
    corollary_1_2_of_global_flows hk hkn hc hp hm hweak hmin hcont hflow hest.precompact hrank
  have hB : Continuous (fun u : Directions n => B.s u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  refine ⟨B, _, Approximation.compact_body hB, Approximation.convex_body _,
    (Approximation.mem_interior_iff hB).mpr ?_, ?_, hs, he⟩
  · intro u
    simpa only [Homotopy.gap, inner_zero_left, sub_zero] using B.positive u
  · apply Approximation.isSupport_of_radius (fun u => (B.smooth u).differentiableAt (by simp))
      B.positive
    intro u v ho
    obtain ⟨r, hr, h⟩ := B.strict_hessian hs u v ho
    exact ⟨r, hr.le, h⟩

end ChristoffelMinkowski.Spherical
