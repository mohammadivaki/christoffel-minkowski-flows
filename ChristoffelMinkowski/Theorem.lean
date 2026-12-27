module

public import ChristoffelMinkowski.StrictTheorem
public import ChristoffelMinkowski.GuanMaRegularity
public import ChristoffelMinkowski.GuanMaFamily
public import ChristoffelMinkowski.WeakCompactness

/-!
# Corollary 1.2
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ}
    {φ : Ambient n → ℝ} {X : C(Directions n, Ambient n)}

/-- Corollary 1.2. The unit sphere suffices as
initial hypersurface for all the strictly convex data in Lemma 7.1.
The estimates required from Guan and Ma are proved for this family in
GuanMaFamily and GuanMaFullRank. -/
theorem corollary_1_2 (hk : 0 < k) (hkn : k < n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (Approximation.root k φ) r) :
    ∃ B, SmoothSolution k φ B := by
  have hflow (ψ : Ambient n → ℝ) (hd : WeakLimit.StrictData (area n) k ψ) :
      ∃ W, Converges k ψ W := by
    obtain ⟨W, _, _, _, _, hw, _⟩ :=
      theorem_1_1 hk hkn.le hd (strict_sphere n)
    exact ⟨W, hw⟩
  obtain ⟨B, _, _, _, _, _, hs, he⟩ :=
    weak_case_from_strict hk hkn.le hc hp hm hweak hflow
  have hd : Prescribed k (fun u : Directions n => B.s u.val)
      (fun u => pk k (B.radii u)) :=
    fun u => ⟨_, ⟨hs u, B.principal u⟩, rfl⟩
  exact ⟨B, smooth_solution hs (fun u => congrFun (hd.density_unique he) u)⟩

alias corollary_1_2_smooth := corollary_1_2

end ChristoffelMinkowski.Spherical
