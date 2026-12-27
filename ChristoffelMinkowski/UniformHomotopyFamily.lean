module

public import ChristoffelMinkowski.UniformHomotopyBounds

/-!
# One bound for the full homotopy

The graph of the centers over the closed parameter interval is compact.
The index of the estimate consists of a parameter less than one and
a solution at that parameter. No choice or continuity of the solutions
as a function of the parameter is required.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open ProductSupport Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {z : ℝ → Ambient n}

/-- Bounds through order m for all smooth strictly convex solutions
along the homotopy of Lemma 7.1, with the Steiner point as origin. -/
theorem uniform_homotopy (hk : 0 < k) (hkn : k ≤ n)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hz : ContinuousOn z (Icc (0 : ℝ) 1))
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u, 0 < Homotopy.gap
      (Homotopy.interpolate (Approximation.root k φ) τ) (z τ) u)
    (hs : ∀ τ ∈ Ico (0 : ℝ) 1, WeakLimit.StrictData (area n) k
      (Homotopy.extension k φ (τ,z τ))) (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ τ ∈ Ico (0 : ℝ) 1, ∀ B : WeakLimit.Support (Ambient n) n,
      ∀ hb : B.Strict, B.Solves k (Homotopy.extension k φ (τ,z τ)) →
        ∀ j ≤ m, ∀ x ∈ tube n,
          ‖iteratedFDeriv ℝ j (GuanMa.radial (GuanMa.normalize B hb)).s x‖ ≤ C := by
  let a := fun τ => WithLp.toLp 2 (τ,z τ)
  let P := a '' Icc (0 : ℝ) 1
  have hP : IsCompact P := isCompact_Icc.image_of_continuousOn
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hz))
  have hpa : P ⊆ admissible k φ := by
    rintro _ ⟨τ,hτ,rfl⟩
    exact hg τ hτ
  let ι := {q : ℝ × WeakLimit.Support (Ambient n) n //
    q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2.Strict ∧ q.2.Solves k (data k φ (a q.1))}
  let A (i : ι) := a i.val.1
  let B (i : ι) := i.val.2
  have ha (i : ι) : A i ∈ P := ⟨_,Ico_subset_Icc_self i.prop.1,rfl⟩
  have hd (i : ι) : WeakLimit.StrictData (area n) k (data k φ (A i)) := hs _ i.prop.1
  have hB (i : ι) : (B i).Strict ∧ (B i).Solves k (data k φ (A i)) := i.prop.2
  obtain ⟨C,hC,hu⟩ := (uniform_compact hk hkn hc hp hP hpa ha hd B hB m).uniform
  exact ⟨C,hC,fun τ hτ D hb he j hj => hu j hj ⟨(τ,D),hτ,hb,he⟩⟩

end ChristoffelMinkowski.Spherical
