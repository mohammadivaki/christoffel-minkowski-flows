module

public import ChristoffelMinkowski.PaperResult
public import ChristoffelMinkowski.PaperScale

/-!
# Uniqueness of the limit in (6.6)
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

theorem bodyOf_dilate (ha : 0 < a) (hy : InitialHypersurface Y) :
    bodyOf (scale_hypersurface ha hy) = a • bodyOf hy := by
  refine eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u => ?_
  rw [bodyOf_support,scale_support ha,innerSupportFun_smul_eq_mul_of_nonneg ha.le,
    bodyOf_support]

theorem bodyOf_measure (hkn : k ≤ n) (hy : InitialHypersurface Y)
    (he : Prescribed k (Embedding.support Y) φ) :
    areaMeasure k (bodyOf hy) = prescribedMeasure k φ := by
  apply areaMeasure_of_prescribed hkn ((bodyOf_smooth hy).of_le (by simp))
  simpa only [bodyOf_support] using he

/-- At fixed $W_{n-k}$ there is exactly one centered body and one
positive constant in (6.6). No regularity is imposed on the competitors. -/
theorem unique_limit_6_6 (hk : 0 < k) (hkn : k ≤ n)
    (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho)
    (hy : InitialHypersurface Y) :
    ∃! q : ConvexBody (Ambient n) × ℝ, 0 < q.2 ∧ Full q.1 ∧
      centroid (q.1 : Set (Ambient n)) = 0 ∧
      quermassintegralMixed (n-k) q.1 = quermassintegralMixed (n-k) (bodyOf hy) ∧
      areaMeasure k q.1 = prescribedMeasure k (fun u => q.2 * φ u) := by
  obtain ⟨_,_,_,_,_,Z,hZ,γ,hγ,hz,hw,_,_,hp',_⟩ :=
    theorem_1_1_normalized hk hkn hs hp hm hc hy
  have he := bodyOf_measure hkn hZ hp'
  refine ⟨(bodyOf hZ,γ),⟨hγ,bodyOf_full hZ,hz,hw,he⟩,?_⟩
  rintro ⟨K,δ⟩ ⟨hd,hK,h₀,hv,hf⟩
  obtain ⟨h₁,h₂⟩ := unique_6_6 hk hkn hK (bodyOf_full hZ) (h₀.trans hz.symm)
    (hv.trans hw.symm) hd hγ hf he
  exact Prod.ext h₂ h₁

end ChristoffelMinkowski.Paper

