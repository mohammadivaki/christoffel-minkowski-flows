module

public import ChristoffelMinkowski.MixedMinimum

/-!
# Homogeneity of the area measures

Replacing a single argument in the mixed area measure by its
dilate multiplies the measure by the dilation factor.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)} [IsFiniteMeasure μ]

theorem scale_slots {a : ℝ} (ha : 0 ≤ a)
    (C : Fin (n+1-1) → ConvexBody (Ambient n)) (s : Finset (Fin (n+1-1))) :
    mixedAreaMeasure (fun j => if j ∈ s then a • C j else C j) =
      ENNReal.ofReal (a ^ s.card) • mixedAreaMeasure C := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let D (l) := if l ∈ s then a • C l else C l
    have h₁ : (fun l => if l ∈ insert j s then a • C l else C l) =
        Function.update D j (a • C j) := by
      funext l
      by_cases hl : l = j
      · simp [hl]
      · simp [D,hl]
    have h₂ : Function.update D j (C j) = D := by
      funext l
      by_cases hl : l = j
      · simp [D,hl,hj]
      · simp [hl]
    rw [h₁,mixedAreaMeasure_update_smul D j ha,h₂]
    change ENNReal.ofReal a • mixedAreaMeasure D = _
    rw [show mixedAreaMeasure D = _ from ih,smul_smul,Finset.card_insert_of_notMem hj,
      pow_succ',ENNReal.ofReal_mul ha]

/-- With the index convention of §1, Sᵢ has degree n − i. -/
theorem area_measure_scale {a : ℝ} (ha : 0 ≤ a) (hi : i ≤ n)
    (K : ConvexBody (Ambient n)) :
    areaMeasure (n-i) (a • K) = ENNReal.ofReal (a ^ (n-i)) • areaMeasure (n-i) K := by
  let s := (Finset.univ : Finset (Fin (n-i))).map
    (Fin.castLEEmb (show n-i ≤ n+1-1 by omega))
  have hs : s.card = n-i := by simp [s]
  have hm (j : Fin (n+1-1)) : j ∈ s ↔ j.val < n-i := by
    constructor
    · intro hj
      obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hj
      exact l.isLt
    · intro hj
      exact Finset.mem_map.mpr ⟨⟨j.val,hj⟩,Finset.mem_univ _,rfl⟩
  let C (j : Fin (n+1-1)) := if j.val < n-i then K else closedUnitBall _
  have h := scale_slots ha C s
  rw [hs] at h
  rw [areaMeasure_def,areaMeasure_def,← h]
  congr 1
  funext j
  by_cases hj : j.val < n-i <;> simp [C,hm,hj]

end ChristoffelMinkowski.Introduction
