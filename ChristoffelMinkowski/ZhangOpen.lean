module

public import ChristoffelMinkowski.ZhangSolve
public import ChristoffelMinkowski.ZhangEstimate

/-!
# Openness for even prescribed densities
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {R : ℝ}

/-- The linearization is an isomorphism on even data. -/
theorem inverse (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hp : Positive f) :
    ∃ A > 0, Solvable α k f ∧ Estimate α A k f := by
  obtain ⟨A,hA,h⟩ := uniform_inverse hk hkn hα ha hf hp
  have he : ∀ t ∈ Icc (0:ℝ) 1, Estimate α A k (path f t) :=
    fun t ht => @h t ht
  have hend : Estimate α A k (path f 1) := he 1 (right_mem_Icc.mpr zero_le_one)
  rw [path_one] at hend
  refine ⟨A,hA,?_,hend⟩
  intro p B hp hc
  exact solve_path hk hkn hα ha hf hA he hp hc

/-- The Hölder ball about the prescribed density can be chosen small
enough that its inverse lies in any given neighborhood of f. -/
theorem support_open (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hp : Positive f) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ p : Directions n → ℝ, Even p → Control α B (p - P k f) →
      ∃ g, Positive g ∧ Bound α (R + ε) g ∧ Bound α ε (g-f) ∧ P k g = p := by
  obtain ⟨A,hA,hs,he⟩ := inverse hk hkn hα ha hf hp
  obtain ⟨δ,hδ,hd⟩ := hp.perturb hf.toRegular
  obtain ⟨η,_,hη,B,hB,hb,h⟩ := prescribed_correction hA hf hs he _
    (lt_min hδ hε)
  obtain ⟨hδ',hε'⟩ := le_min_iff.mp hη
  refine ⟨B,hB,?_⟩
  intro p h₁ h₂
  obtain ⟨x,hx,he'⟩ := (prescribed_local k hf.toRegular p).solve hα hA hb (h p h₁ h₂)
  exact ⟨f+x,hd (hx.mono hδ'),hf.add (hx.mono hε'),by simpa only [add_sub_cancel_left] using hx.mono hε',
    (sub_eq_zero.mp he').symm⟩

end ChristoffelMinkowski.Zhang
