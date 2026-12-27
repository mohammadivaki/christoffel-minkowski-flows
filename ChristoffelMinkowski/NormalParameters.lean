module

public import ChristoffelMinkowski.FinalDilation

/-!
# The change of parameters in the convergence statement

At time t the change of parameters is the outward unit normal map of the
original embedding. Translation and a positive dilation preserve this map.
The argument uses uniqueness of a supporting normal at each point.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t a : ℝ}

/-- The identification of the two images fixes the change of parameters. -/
theorem normal_parameters {B : WeakLimit.Support (Ambient n) n} (hs : B.Strict)
    (hw : SolvesAt k φ W t) {c : Ambient n} (ha : 0 < a)
    (hr : range B.embedding = range (fun y => a • ((W t).X y - c))) :
    ∃ ν : Directions n ≃ₜ Directions n, (∀ y, ν y = (W t).ν y) ∧
      ∀ u, B.embedding u = a • ((W t).X (ν.symm u) - c) := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hid (y) : B.embedding ((W t).ν y) = a • ((W t).X y - c) := by
    obtain ⟨u, hu⟩ := (show a • ((W t).X y - c) ∈ range B.embedding by
      rw [hr]; exact mem_range_self y)
    have h : Embedding.Contact B.embedding ((W t).ν y) u := by
      intro v
      obtain ⟨z, hz⟩ := (show B.embedding v ∈ range (fun y => a • ((W t).X y - c)) by
        rw [← hr]; exact mem_range_self v)
      rw [← hz, hu, real_inner_smul_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
      exact mul_le_mul_of_nonneg_left (sub_le_sub (hw.outward.supporting y z) le_rfl) ha.le
    have e : u = (W t).ν y := (B.embedding_outward hs).unique _ u h
    exact e ▸ hu
  have hb : Function.Bijective (W t).ν := by
    constructor
    · intro y z he
      have h := (hid y).symm.trans ((congrArg B.embedding he).trans (hid z))
      exact hw.injective (sub_left_inj.mp ((smul_right_inj ha.ne').mp h))
    · intro u
      obtain ⟨y, hy⟩ := (show B.embedding u ∈ range (fun y => a • ((W t).X y - c)) by
        rw [← hr]; exact mem_range_self u)
      exact ⟨y, B.embedding_injective hs ((hid y).trans hy)⟩
  let e := Equiv.ofBijective (W t).ν hb
  have hc : Continuous e := by
    apply (B.embedding_closed hs).isEmbedding.continuous_iff.mpr
    rw [show B.embedding ∘ e = fun y => a • ((W t).X y - c) from funext hid]
    exact (continuous_const (y := a)).smul ((W t).X.continuous.sub (continuous_const (y := c)))
  let ν := hc.homeoOfEquivCompactToT2
  refine ⟨ν, fun _ => rfl, fun u => ?_⟩
  have h : B.embedding (ν (ν.symm u)) = a • ((W t).X (ν.symm u) - c) := hid _
  rwa [ν.apply_symm_apply] at h

end ChristoffelMinkowski.Spherical
