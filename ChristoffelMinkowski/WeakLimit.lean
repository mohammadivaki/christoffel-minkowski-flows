module

public import ChristoffelMinkowski.SupportData
public import ChristoffelMinkowski.Homotopy

/-!
# The limit in Corollary 1.2

We pass to the limit in the elementary symmetric polynomial. At this
stage we assume solvability for strict data, compactness for the
corresponding solutions and full rank. In Theorem.lean these hypotheses are
proved for the family of Lemma 7.1.
-/

public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.WeakLimit

open Homotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n k : ℕ}

section Data

variable [MeasurableSpace E] (μ : Measure (Sphere E))

/-- The strict case of the elliptic solvability assertion. -/
@[expose] def StrictExistence (n k : ℕ) : Prop :=
  ∀ ψ : E → ℝ, StrictData μ k ψ → ∃ S : Support E n, S.Strict ∧ S.Solves k ψ

/-- Compactness of the solutions for one approximating sequence. -/
@[expose] def PrecompactFamily (n k : ℕ) (ψ : ℕ → E → ℝ) : Prop :=
    ∀ A : ℕ → Support E n, (∀ j, (A j).Strict ∧ (A j).Solves k (ψ j)) →
      ∃ (S : Support E n) (σ : ℕ → ℕ), StrictMono σ ∧
        ∀ u, Tendsto (fun j => (A (σ j)).radii u) atTop (𝓝 (S.radii u))

/-- Compactness input for the approximation. Only pointwise convergence of
the ordered radii to those of a smooth support function is required. -/
@[expose] def Precompact (n k : ℕ) (φ : E → ℝ) : Prop :=
  ∀ ψ : ℕ → E → ℝ, (∀ j, StrictData μ k (ψ j)) → SmoothLimit ψ φ →
    PrecompactFamily n k ψ

end Data

/-- The full rank conclusion of [GM03, Thm. 1.2] for the prescribed data. -/
@[expose] def FullRank (n k : ℕ) (φ : E → ℝ) : Prop :=
  ∀ S : Support E n, (∀ u i, 0 ≤ S.radii u i) → S.Solves k φ → S.Strict

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure (Sphere E)) {φ : E → ℝ}

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem solve_limit_family (hex : StrictExistence μ n k)
    (hrank : FullRank n k φ) {ψ : ℕ → E → ℝ}
    (hs : ∀ j, StrictData μ k (ψ j)) (hlim : SmoothLimit ψ φ)
    (hcomp : PrecompactFamily n k ψ) :
    ∃ S : Support E n, S.Strict ∧ S.Solves k φ := by
  choose A hA using fun j => hex (ψ j) (hs j)
  obtain ⟨S, σ, hσ, hS⟩ := hcomp A hA
  have hn : ∀ u i, 0 ≤ S.radii u i := by
    intro u i
    exact ge_of_tendsto ((tendsto_pi_nhds.mp (hS u)) i)
      (Eventually.of_forall fun j => ((hA (σ j)).1 u i).le)
  have he : S.Solves k φ := by
    intro u
    have H := ((continuous_pk (n := n) k).tendsto _).comp (hS u)
    have H' := (hlim.pointwise u).comp hσ.tendsto_atTop
    exact tendsto_nhds_unique H (H'.congr (fun j => ((hA (σ j)).2 u).symm))
  exact ⟨S, hrank S hn he, he⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem solve_limit (hex : StrictExistence μ n k) (hcomp : Precompact μ n k φ)
    (hrank : FullRank n k φ) {ψ : ℕ → E → ℝ}
    (hs : ∀ j, StrictData μ k (ψ j)) (hlim : SmoothLimit ψ φ) :
    ∃ S : Support E n, S.Strict ∧ S.Solves k φ := by
  exact solve_limit_family μ hex hrank hs hlim (hcomp ψ hs hlim)

end ChristoffelMinkowski.WeakLimit
