module

public import ChristoffelMinkowski.GlobalFlow
public import ChristoffelMinkowski.Approximation

/-!
# Reduction of the weak problem to strict existence, compactness and full rank
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Spherical

open Set MeasureTheory Filter Topology WeakLimit
open scoped RealInnerProductSpace ContDiff

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

/-- The strict solvability input in Section 7 follows from compact flows
for the strict data. Only one starting hypersurface per datum is needed. -/
theorem strict_existence_of_flows (hk : 0 < k) (hkn : k ≤ n)
    (hflow : ∀ ψ : Ambient n → ℝ, StrictData (area n) k ψ → Nonempty (CompactFlow E k ψ)) :
    StrictExistence (area n) n k := by
  intro ψ hd
  obtain ⟨F⟩ := hflow ψ hd
  obtain ⟨_, _, _, _, _, _, _, B, hs, he, _⟩ := F.limit hk hkn hd
  exact ⟨B, hs, he⟩

/-- The conditional conclusion of Corollary 1.2 with the strict case
derived from the flow and with the support equation on the round sphere. -/
theorem weak_existence_of_flows (hk : 0 < k) (hkn : k < n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r)
    (hmin : Approximation.InteriorMinimizers (area n) k (Approximation.root k φ))
    (hcont : Approximation.EntropyContinuity (area n) k (Approximation.root k φ))
    (hflow : ∀ ψ : Ambient n → ℝ, StrictData (area n) k ψ → Nonempty (CompactFlow E k ψ))
    (hcomp : Precompact (area n) n k φ) (hrank : FullRank n k φ) :
    ∃ B : Support (Ambient n) n, B.Strict ∧
      Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  obtain ⟨B, hs, he⟩ := Approximation.corollary_1_2 (area n) hk hkn
    (by simp [Ambient]) hc hp hm hweak hmin hcont
    (strict_existence_of_flows hk hkn.le hflow) hcomp (fun _ _ => hrank)
  exact ⟨B, hs, prescribed_of_solution hs he⟩

/-- The application of the flow to Corollary 1.2. The entropy inputs are
those of [Iva16]. Compactness and constant rank are the inputs from [GM03].
For each strict datum we need only one initial hypersurface. -/
theorem corollary_1_2_of_global_flows (hk : 0 < k) (hkn : k < n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r)
    (hmin : Approximation.InteriorMinimizers (area n) k (Approximation.root k φ))
    (hcont : Approximation.EntropyContinuity (area n) k (Approximation.root k φ))
    (hflow : ∀ ψ : Ambient n → ℝ, WeakLimit.StrictData (area n) k ψ →
      Nonempty (GlobalFlow E k ψ))
    (hcomp : WeakLimit.Precompact (area n) n k φ) (hrank : WeakLimit.FullRank n k φ) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧
      Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  apply weak_existence_of_flows (E := E) hk hkn hc hp hm hweak hmin hcont _ hcomp hrank
  intro ψ hd
  obtain ⟨F⟩ := hflow ψ hd
  exact ⟨F.toCompactFlow hkn.le hd⟩

end ChristoffelMinkowski.Spherical
