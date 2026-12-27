module

public import ChristoffelMinkowski.PaperAreaNormalization
public import ChristoffelMinkowski.SupportRadius

/-!
# Passage from a support on the sphere to the centered body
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

theorem bodySupport_smooth_iff :
    Smooth (bodySupport K) ↔ ContDiffOn ℝ ∞ K.innerSupportFun {0}ᶜ := by
  constructor
  · intro hs
    have he : K.innerSupportFun = fun x => ‖x‖ * radial (bodySupport K) (unit x) := by
      funext x
      by_cases hx : x = 0
      · simp [hx]
      let u : Directions n := ⟨unit x,unit_mem hx⟩
      change K.innerSupportFun x = ‖x‖ * radial (bodySupport K) u.val
      rw [radial_val,bodySupport,← K.innerSupportFun_smul_of_nonneg _ (norm_nonneg _)]
      exact congrArg _ (Cone.norm_unit hx).symm
    rw [he]
    intro x hx
    exact ((contDiffAt_norm ℝ hx).mul
      (((smooth_iff.mp hs) ⟨_,unit_mem hx⟩).comp (f := unit) _ (unit_smooth hx))).contDiffWithinAt
  · intro hs u
    have hx : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    exact ⟨K.innerSupportFun,hs.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx),
      Eventually.of_forall fun _ => rfl⟩

theorem support_measure (hkn : k ≤ n) (hs : Smooth (bodySupport K))
    (he : Prescribed k (bodySupport K) φ) :
    areaMeasure k K = prescribedMeasure k φ :=
  areaMeasure_of_prescribed hkn ((bodySupport_smooth_iff.mp hs).of_le (by simp)) he

/-- Translation preserves the pointwise equation and smoothness
of the homogeneous support away from the origin. -/
theorem prescribed_translate (hs : Smooth (bodySupport K)) (he : Prescribed k (bodySupport K) φ)
    (z : Ambient n) :
    Smooth (bodySupport (z +ᵥ K)) ∧ Prescribed k (bodySupport (z +ᵥ K)) φ := by
  have hh : bodySupport (z +ᵥ K) = fun u => bodySupport K u - ⟪-z,u.val⟫ := by
    funext u
    rw [bodySupport,bodySupport,innerSupportFun_vadd,inner_neg_left,sub_neg_eq_add,add_comm]
  rw [hh]
  refine ⟨?_,he.translate (-z)⟩
  intro u
  obtain ⟨f,hf,h⟩ := hs u
  exact ⟨fun x => f x - ⟪-z,x⟫,hf.sub (contDiffAt_const.inner ℝ contDiffAt_id),
    h.mono fun _ hv => congrArg (· - _) hv⟩

theorem solution_center (hk : 0 < k) (hkn : k ≤ n)
    (hK : Full K) (hs : Smooth (bodySupport K)) (he : Prescribed k (bodySupport K) φ) :
    ∃ L : ConvexBody (Ambient n), Full L ∧ centroid (L : Set (Ambient n)) = 0 ∧
      areaMeasure k L = prescribedMeasure k φ ∧ Smooth (bodySupport L) ∧
      L.IsC2Plus ∧ Prescribed k (bodySupport L) φ ∧
      ∀ M : ConvexBody (Ambient n), Full M → centroid (M : Set (Ambient n)) = 0 →
        areaMeasure k M = prescribedMeasure k φ → M = L := by
  let z := -centroid (K : Set (Ambient n))
  let L := z +ᵥ K
  have hz : centroid (L : Set (Ambient n)) = 0 := by
    rw [show L = z +ᵥ K from rfl,centroid_vadd hK]
    exact add_neg_cancel _
  obtain ⟨hl,he'⟩ := prescribed_translate hs he z
  have hm := support_measure hkn hl he'
  have hc := Area.isC2Plus_of_prescribed ((bodySupport_smooth_iff.mp hl).of_le (by simp)) he'
  refine ⟨L,hK.vadd z,hz,hm,hl,hc,he',?_⟩
  exact fun M hM h₀ hf => centered_unique hk hkn hM (hK.vadd z) (h₀.trans hz.symm) (hf.trans hm.symm)

/-- A smooth solution of (1.1) fixes the regularity of every convex
body with the same area measure through (1.5). -/
theorem regular_of_same_measure (hk : 0 < k) (hkn : k ≤ n)
    (hK : Full K) (hs : Smooth (bodySupport K)) (he : Prescribed k (bodySupport K) φ)
    (hL : Full L) (hl : areaMeasure k L = prescribedMeasure k φ) :
    Smooth (bodySupport L) ∧ L.IsC2Plus ∧ Prescribed k (bodySupport L) φ := by
  have hh : areaMeasure (n-(n-k)) L = areaMeasure (n-(n-k)) K := by
    rw [Nat.sub_sub_self hkn,hl,support_measure hkn hs he]
  obtain ⟨z,rfl⟩ := solution_translate (i := n-k) (by omega) hL hK hh
  obtain ⟨hs',he'⟩ := prescribed_translate hs he z
  exact ⟨hs',Area.isC2Plus_of_prescribed ((bodySupport_smooth_iff.mp hs').of_le (by simp)) he',he'⟩

end ChristoffelMinkowski.Paper

