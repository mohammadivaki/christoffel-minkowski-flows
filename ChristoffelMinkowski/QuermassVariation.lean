module

public import ChristoffelMinkowski.QuermassSteiner
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First variation of the quermassintegrals

Replace each of the d − i occurrences of K by K + tL in turn.
Multilinearity writes the change at each step as t times a mixed
volume. As t decreases to zero these mixed volumes have the same
limit by symmetry and continuity.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace ChristoffelMinkowski.Introduction

namespace Quermass

variable {d i j : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin d)))

theorem zero_scale : (0:ℝ) • K = 0 := by
  apply SetLike.coe_injective
  rw [coe_smul,Set.zero_smul_set K.nonempty,coe_zero]

def varying (i j : ℕ) (t : ℝ) (r : Fin d) : ConvexBody (EuclideanSpace ℝ (Fin d)) :=
  if r.val < j then K + t • L else
    if r.val + i < d then K else closedUnitBall _

theorem varying_zero (i : ℕ) (t : ℝ) :
    mixedVolume (varying K L i 0 t) = quermassintegralMixed i K := by
  unfold varying
  simp [quermassintegralMixed_def]

theorem varying_last (i : ℕ) (t : ℝ) :
    mixedVolume (varying K L i (d-i) t) = quermassintegralMixed i (K + t • L) := by
  rw [quermassintegralMixed_def]
  congr 1
  funext r
  by_cases h : r.val + i < d
  · simp [varying,h,show r.val < d-i by omega]
  · simp [varying,h,show ¬r.val < d-i by omega]

theorem varying_step (hj : j < d-i) (t : ℝ) (ht : 0 ≤ t) :
    mixedVolume (varying K L i (j+1) t) = mixedVolume (varying K L i j t) +
      t * mixedVolume (Function.update (varying K L i j t) ⟨j,by omega⟩ L) := by
  let a : Fin d := ⟨j,by omega⟩
  have he : varying K L i (j+1) t =
      Function.update (varying K L i j t) a (K + t • L) := by
    funext r
    by_cases h : r = a
    · subst r
      simp [varying,a]
    rw [Function.update_of_ne h]
    have hn : r.val ≠ j := fun hr => h (Fin.ext hr)
    simp only [varying,show r.val < j + 1 ↔ r.val < j by omega]
  have ha : varying K L i j t a = K := by
    simp [varying,a,show j + i < d by omega]
  have hu : Function.update (varying K L i j t) a K = varying K L i j t := by
    simpa only [ha] using Function.update_eq_self a (varying K L i j t)
  rw [he,mixedVolume_update_add,mixedVolume_update_smul _ _ ht,hu]


theorem at_zero (hj : j < d-i) :
    mixedVolume (Function.update (varying K L i j 0) ⟨j,by omega⟩ L) =
      mixedQuermassintegral i K L := by
  let a : Fin d := ⟨j,by omega⟩
  let b : Fin d := ⟨d-i-1,by omega⟩
  have he (r : Fin d) : varying K L i j 0 r =
      if r.val + i < d then K else closedUnitBall _ := by
    by_cases h : r.val < j
    · simp [varying,h,zero_scale,show r.val + i < d by omega]
    · simp [varying,h]
  rw [← mixedVolume_comp_perm _ (Equiv.swap a b),mixedQuermassintegral_def]
  congr 1
  funext r
  rw [Function.comp_apply]
  by_cases hb : r = b
  · subst r
    rw [Equiv.swap_apply_right]
    change Function.update (varying K L i j 0) a L a = _
    rw [Function.update_self,show b.val + i + 1 = d by dsimp [b]; omega]
    simp
  by_cases ha : r = a
  · subst r
    rw [Equiv.swap_apply_left,Function.update_of_ne (Ne.symm hb),he]
    have hl : a.val + i + 1 < d := by
      have hn : j ≠ d-i-1 := fun h => hb (Fin.ext h)
      dsimp [a]
      omega
    simp [hl,show b.val + i < d by dsimp [b]; omega]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,Function.update_of_ne ha,he]
  have hn : r.val + i + 1 ≠ d := fun h => hb (Fin.ext (by dsimp [b]; omega))
  simp only [show r.val + i < d ↔ r.val + i + 1 < d by omega,hn,↓reduceIte]

theorem continuous_replacement (hj : j < d-i) :
    Continuous (fun t => mixedVolume (Function.update (varying K L i j t) ⟨j,by omega⟩ L)) := by
  apply continuous_mixedVolume.comp
  apply continuous_pi
  intro r
  by_cases hr : r = ⟨j,by omega⟩
  · subst r
    simp only [Function.update_self]
    exact continuous_const
  rw [show (fun t => Function.update (varying K L i j t) ⟨j,by omega⟩ L r) =
    (fun t => varying K L i j t r) by funext t; rw [Function.update_of_ne hr]]
  by_cases h : r.val < j
  · simp only [varying,h,↓reduceIte]
    exact continuous_const.add (continuous_id.smul continuous_const)
  · simp only [varying,h,↓reduceIte]
    exact continuous_const

theorem difference_quotient (hj : j ≤ d-i) :
    Tendsto (fun t => (mixedVolume (varying K L i j t) - quermassintegralMixed i K) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((j:ℝ) * mixedQuermassintegral i K L)) := by
  induction j with
  | zero =>
    simp only [varying_zero,sub_self,zero_div,Nat.cast_zero,zero_mul]
    exact tendsto_const_nhds
  | succ j ih =>
    have hj' : j < d-i := hj
    have hc := (continuous_replacement K L hj').continuousWithinAt
      (s := Ioi (0 : ℝ)) (x := 0)
    have hh := (ih hj'.le).add hc.tendsto
    rw [at_zero K L hj'] at hh
    rw [Nat.cast_succ,add_mul,one_mul]
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [varying_step K L hj' t ht'.le]
    field_simp
    ring

end Quermass

variable {n i : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin (n+1))))

/-- The right derivative of Wᵢ under Minkowski addition. -/
theorem quermass_first_variation (hi : i ≤ n) :
    HasDerivWithinAt (fun t : ℝ => quermassintegralMixed i (K + t • L))
      (((n:ℝ)+1-i) * mixedQuermassintegral i K L) (Ici 0) 0 := by
  have hh := Quermass.difference_quotient K L (i := i) le_rfl
  simp only [Quermass.varying_last,Nat.cast_sub (show i ≤ n+1 by omega),
    Nat.cast_add,Nat.cast_one] at hh
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left]
  exact hh.congr fun t => by simp [slope_def_field,Quermass.zero_scale]

/-- Difference quotient in the normalization of Section 1. -/
theorem quermass_limit (hi : i ≤ n) :
    Tendsto (fun t : ℝ => ((n:ℝ)+1-i)⁻¹ *
      ((quermassintegralMixed i (K + t • L) - quermassintegralMixed i K) / t))
      (𝓝[>] (0:ℝ)) (𝓝 (mixedQuermassintegral i K L)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (quermass_first_variation K L hi)
  rw [Ici_sdiff_left] at h
  have hn : (n:ℝ) + 1 - i ≠ 0 := by
    have hl : (i:ℝ) ≤ n := by exact_mod_cast hi
    linarith
  simpa only [slope_def_field,Quermass.zero_scale,add_zero,sub_zero,
    inv_mul_cancel_left₀ hn] using h.const_mul (((n:ℝ)+1-i)⁻¹)
/-- The area measure Sᵢ(K) represents the normalized right derivative
simultaneously for all convex bodies L. -/
theorem quermass_variation_formula (hi : i ≤ n) :
    Tendsto (fun t : ℝ => ((n:ℝ)+1-i)⁻¹ *
      ((quermassintegralMixed i (K + t • L) - quermassintegralMixed i K) / t))
      (𝓝[>] (0:ℝ)) (𝓝 (((n:ℝ) + 1)⁻¹ *
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
          L.innerSupportFun u.val ∂areaMeasure (n-i) K)) := by
  rw [← mixed_quermass_integral K L hi]
  exact quermass_limit K L hi

end ChristoffelMinkowski.Introduction
