module

public import ChristoffelMinkowski.PaperPrescribedBody
public import ChristoffelMinkowski.Statements

/-!
# Corollary 1.2 in terms of area measures
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy


open Introduction ConvexBody
open scoped Pointwise ENNReal

variable {n k : ℕ} {φ : Directions n → ℝ} {K L : ConvexBody (Ambient n)}
    {a γ δ V : ℝ} {Y : C(Directions n, Ambient n)}

/-- Corollary 1.2, with uniqueness up to translation as in (1.5).
The uniqueness clause ranges over all convex bodies of nonempty
interior with the prescribed area measure. -/
theorem corollary_1_2_centered (hk : 0 < k) (hkn : k < n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho) :
    ∃ L : ConvexBody (Ambient n), Full L ∧ centroid (L : Set (Ambient n)) = 0 ∧
      areaMeasure k L = prescribedMeasure k φ ∧ Smooth (bodySupport L) ∧
      L.IsC2Plus ∧ Prescribed k (bodySupport L) φ ∧
      ∀ M : ConvexBody (Ambient n), Full M → centroid (M : Set (Ambient n)) = 0 →
        areaMeasure k M = prescribedMeasure k φ → M = L := by
  obtain ⟨s,K,h₁,h₂,h₃,h₄,h₅,_,he⟩ := corollary_1_2 hk hkn hs hp hm hc
  let L : ConvexBody (Ambient n) := ⟨K,h₃.convex,h₂,0,interior_subset h₄⟩
  have hh : bodySupport L = s := funext fun u => (support_maximum L u).unique (h₅ u)
  exact solution_center hk hkn.le (K := L) ⟨0,h₄⟩ (hh.symm ▸ h₁) (hh.symm ▸ he)

/-- In particular, every solution of the measure prescription under
the hypotheses of Corollary 1.2 has smooth support and positive radii. -/
theorem corollary_1_2_measure (hk : 0 < k) (hkn : k < n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 ≤ radius (root k φ) u v ho)
    (hK : Full K) :
    areaMeasure k K = prescribedMeasure k φ ↔
      Smooth (bodySupport K) ∧ K.IsC2Plus ∧ Prescribed k (bodySupport K) φ := by
  obtain ⟨L,hL,_,_,hl,_,he,_⟩ := corollary_1_2_centered hk hkn hs hp hm hc
  exact ⟨regular_of_same_measure hk hkn.le hL hl he hK,
    fun h => support_measure hkn.le h.1 h.2.2⟩

end ChristoffelMinkowski.Paper

