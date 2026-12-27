module

public import ChristoffelMinkowski.GuanMaData

/-!
# Guan and Ma, Theorem 3.3, in the proof of Corollary 1.2

The estimate at a single finite order applies to one normalized solution.
The constant is uniform for data with a common lower bound and a common
Lipschitz bound at that order. We arrange these conditions for the smooth
approximation, then pass from estimates on the sphere to estimates in
a fixed neighborhood as required for compactness.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ}

@[simp] theorem unit_dir (u : Directions n) : unit u.val = u.val := by simp [unit]

/-- Retain the degree zero extension in the derivative estimates. The
restriction to the sphere and all the principal radii remain unchanged. -/
def radial (B : WeakLimit.Support (Ambient n) n) : WeakLimit.Support (Ambient n) n where
  s := B.s ∘ unit
  smooth u := by
    have hh : ContDiffAt ℝ ∞ B.s (unit u.val) := by rw [unit_dir]; exact B.smooth u
    exact hh.comp _ (unit_smooth (norm_ne_zero_iff.mp (by simp)))
  positive u := by rw [Function.comp_apply, unit_dir]; exact B.positive u
  radii := B.radii
  ordered := B.ordered
  principal u := by
    simp only [Function.comp_apply, unit_dir]
    exact B.principal u

/-- The integer derivative bounds in (3.8) of Guan and Ma for strictly
convex solutions, using any fixed Hölder exponent in (0,1). The assumption
on the support is their orthogonality condition (3.1). -/
def Estimate (n k : ℕ) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ δ M : ℝ, 0 < δ → 0 < M → ∃ C : ℝ,
    ∀ ψ : Ambient n → ℝ, DataBound ℓ δ M ψ →
    ∀ B : WeakLimit.Support (Ambient n) n,
      B.Strict → Orthogonal B → Admissible k B → B.Solves k ψ →
      ∀ m ≤ ℓ + 1, ∀ u : Directions n, ‖iteratedFDeriv ℝ m (B.s ∘ unit) u.val‖ ≤ C

theorem Estimate.derivativeEstimates (h : Estimate n k)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val) :
    WeakLimit.DerivativeEstimates (area n) n k φ := by
  intro ψ hs ht A hA
  let B := fun j => normalize (A j) (hA j).1
  have he (j) : (B j).Solves k (ψ j) := (hA j).2
  have hb (j) : (B j).Strict := (hA j).1
  have hn (j) : Orthogonal (B j) := normalized _ _
  have ha (j) : Admissible k (B j) :=
    admissible (hs j).positive (fun u i => (hb j u i).le) (he j)
  have hjets (m : ℕ) : JetBound (sphere (0 : Ambient n) 1) (fun j => (radial (B j)).s) m := by
    obtain ⟨δ,hδ,M,hM,hψ⟩ := data_bounds hc hp hs ht (m+1)
    obtain ⟨C,hC⟩ := h (m+1) (by omega) δ M hδ hM
    refine ⟨fun j x hx => (radial (B j)).smooth ⟨x,hx⟩, fun i hi => ⟨C, fun j x hx => ?_⟩⟩
    exact hC _ (hψ j) _ (hb j) (hn j) (ha j) (he j) i (by omega) ⟨x,hx⟩
  have hU (m : ℕ) : JetBound (tube n) (fun j => (radial (B j)).s) m := by
    apply (radial_bounds (hjets m)).congr (tube_open n)
    intro j w hw
    change (B j).s (unit w) = (B j).s (unit (unit w))
    rw [unit_dir (⟨unit w, unit_mem (tube_ne hw)⟩ : Directions n)]
  choose M hM using fun m => (hU m).bound m le_rfl
  exact ⟨fun j => radial (B j), tube n, M, fun _ => rfl, tube_open n, tube_sphere n,
    fun j _ hx => ((hU 0).smooth j _ hx).contDiffWithinAt, hM⟩

theorem Estimate.precompact (h : Estimate n k) (hk : 0 < k)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val) :
    WeakLimit.Precompact (area n) n k φ :=
  (h.derivativeEstimates hc hp).precompact hk hp

end ChristoffelMinkowski.GuanMa
