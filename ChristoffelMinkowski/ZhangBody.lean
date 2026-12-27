module

public import ChristoffelMinkowski.ZhangOpen

/-!
# The neighborhood of admissible even densities in Section 1
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

open ConvexBody Introduction

variable {K L : ConvexBody (Ambient n)}

/-- Origin symmetry, positive radii, and the Hölder bound on the Hessian
of the homogeneous support function. -/
def BodyClass (α : ℝ) (K : ConvexBody (Ambient n)) : Prop :=
  K.IsOriginSymmetric ∧ K.IsC2Plus ∧ Full K ∧
    ∃ C, Control α C (fun u : Directions n => hessianMatrix K.innerSupportFun u.val)

theorem bodyClass_iff :
    BodyClass α K ↔ Positive K.innerSupportFun ∧ ∃ C, Bound α C K.innerSupportFun := by
  constructor
  · rintro ⟨hs,hk,hi,C,hC⟩
    obtain ⟨hf,hp⟩ := (regular_positive_iff K).mpr ⟨hs,hk,hi⟩
    obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.cont_value.continuousOn
    obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.cont_first.continuousOn
    exact ⟨hp,max (max a b) C,hf,
      fun u => (ha u (mem_univ _)).trans ((le_max_left _ _).trans (le_max_left _ _)),
      fun u => (hb u (mem_univ _)).trans ((le_max_right _ _).trans (le_max_left _ _)),
      hC.mono (le_max_right _ _)⟩
  rintro ⟨hp,C,hC⟩
  obtain ⟨hs,hk,hi⟩ := (regular_positive_iff K).mp ⟨hC.toRegular,hp⟩
  exact ⟨hs,hk,hi,C,hC.hessian⟩

def Prescribes (k : ℕ) (K : ConvexBody (Ambient n)) (p : Directions n → ℝ) :=
  Prescribed k (fun u : Directions n => K.innerSupportFun u.val) p

theorem BodyClass.prescribes_iff (hk : 0 < k) (hkn : k ≤ n) (h : BodyClass α K) :
    Prescribes k K p ↔ P k K.innerSupportFun = p := by
  obtain ⟨hp,C,hC⟩ := bodyClass_iff.mp h
  have he := prescribed_of_positive hk hkn hC.toRegular hp
  exact ⟨fun h => he.density_unique h,fun h => h ▸ he⟩

theorem BodyClass.unique (hk : 0 < k) (hkn : k ≤ n) (h₁ : BodyClass α K) (h₂ : BodyClass α L)
    (he : Prescribes k K p) (he' : Prescribes k L p) : K = L := by
  obtain ⟨hp,_,hf⟩ := bodyClass_iff.mp h₁
  obtain ⟨hq,_,hg⟩ := bodyClass_iff.mp h₂
  exact eq_iff_innerSupportFun_eq.mpr (eq_of_P_eq hk hkn hf.toRegular hp hg.toRegular hq
    (((h₁.prescribes_iff hk hkn).mp he).trans ((h₂.prescribes_iff hk hkn).mp he').symm))

theorem BodyClass.density (hk : 0 < k) (hkn : k ≤ n) (h : BodyClass α K)
    (he : Prescribes k K p) :
    Even p ∧ (∀ u, 0 < p u) ∧ ∃ C, Control α C p := by
  obtain ⟨hp,C,hC⟩ := bodyClass_iff.mp h
  rw [← (h.prescribes_iff hk hkn).mp he]
  obtain ⟨B,_,hb⟩ := Control.smooth α C n (Hessian.density_smooth (d := n+1) k)
  exact ⟨P_even k hC.toRegular, P_pos hk hkn hC.toRegular hp,B,hb _ hC.hessian⟩

/-- The neighborhood statement quoted in the introduction, pp. 2376–2377.
The condition on q bounds the supremum and the Hölder seminorm of q−p.
The conclusion includes uniqueness in the origin-symmetric class. -/
theorem neighborhood (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hK : BodyClass α K) (hp : Prescribes k K p) :
    ∃ B > 0, ∀ q : Directions n → ℝ, Even q → Control α B (q-p) →
      ∃! L : ConvexBody (Ambient n), BodyClass α L ∧ Prescribes k L q := by
  obtain ⟨hpos,R,hR⟩ := bodyClass_iff.mp hK
  obtain ⟨B,hB,h⟩ := support_open hk hkn hα ha hR hpos one_pos
  rw [(hK.prescribes_iff hk hkn).mp hp] at h
  refine ⟨B,hB,?_⟩
  intro q hq hq'
  obtain ⟨g,hg,hC,_,he⟩ := h q hq hq'
  obtain ⟨L,_,_,hl⟩ := body_of_positive hC.toRegular hg
  have hh : BodyClass α L := bodyClass_iff.mpr (by rw [hl]; exact ⟨hg,_,hC⟩)
  have he' : Prescribes k L q := (hh.prescribes_iff hk hkn).mpr (by rw [hl,he])
  exact ⟨L,⟨hh,he'⟩,fun _ hy => hy.1.unique hk hkn hh hy.2 he'⟩

end ChristoffelMinkowski.Zhang
