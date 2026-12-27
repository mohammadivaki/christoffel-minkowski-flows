module

public import ChristoffelMinkowski.LemmaSeven
public import ChristoffelMinkowski.GuanMaFullRank

/-!
# The approximation and the full rank argument in Section 7
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Approximation Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ}

/-- The last paragraph of Section 7. The passage to the limit requires
uniform estimates. The constant rank argument applies to the limit. -/
theorem weak_case_of_sequence (hk : 0 < k) (hkn : k ≤ n)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (root k φ) r)
    (hflow : ∀ ψ : Ambient n → ℝ, WeakLimit.StrictData (area n) k ψ →
      ∃ W, Converges k ψ W)
    {ψ : ℕ → Ambient n → ℝ} (hd : ∀ j, WeakLimit.StrictData (area n) k (ψ j))
    (ht : WeakLimit.SmoothLimit ψ φ) (hest : WeakLimit.PrecompactFamily n k ψ) :
    ∃ (B : WeakLimit.Support (Ambient n) n) (K : Set (Ambient n)),
      IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ Support.IsSupport K (fun u => B.s u.val) ∧
      B.Strict ∧ Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  have hex : WeakLimit.StrictExistence (area n) n k := by
    intro f hf
    obtain ⟨W, hW⟩ := hflow f hf
    exact hW.solution hk
  have hr := GuanMa.constant_rank hk hkn hp hweak
  obtain ⟨B, hs, he⟩ := WeakLimit.solve_limit_family (area n) hex hr hd ht hest
  have hB : Continuous (fun u : Directions n => B.s u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  refine ⟨B, _, compact_body hB, convex_body _,
    (mem_interior_iff hB).mpr ?_, ?_, hs, prescribed_of_solution hs he⟩
  · intro u
    simpa only [Homotopy.gap, inner_zero_left, sub_zero] using B.positive u
  · apply isSupport_of_radius (fun u => (B.smooth u).differentiableAt (by simp))
      B.positive
    intro u v ho
    obtain ⟨r, hr, h⟩ := B.strict_hessian hs u v ho
    exact ⟨r, hr.le, h⟩

theorem weak_case (hk : 0 < k) (hkn : k ≤ n)
    (hc : ∀ u : Directions n, ContDiffAt ℝ ∞ φ u.val)
    (hp : ∀ u : Directions n, 0 < φ u.val)
    (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hweak : ∀ (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0),
      ∃ r ≥ 0, Homotopy.HasRadius u v ho (root k φ) r)
    (hflow : ∀ ψ : Ambient n → ℝ, WeakLimit.StrictData (area n) k ψ →
      ∃ W, Converges k ψ W)
    (hest : WeakLimit.Precompact (area n) n k φ) :
    ∃ (B : WeakLimit.Support (Ambient n) n) (K : Set (Ambient n)),
      IsCompact K ∧ Convex ℝ K ∧ 0 ∈ interior K ∧ Support.IsSupport K (fun u => B.s u.val) ∧
      B.Strict ∧ Prescribed k (fun u => B.s u.val) (fun u => φ u.val) := by
  obtain ⟨ψ, hd, ht⟩ := strict_approximation hk hc hp hm hweak
  exact weak_case_of_sequence hk hkn hp hweak hflow hd ht (hest ψ hd ht)

end ChristoffelMinkowski.Spherical
