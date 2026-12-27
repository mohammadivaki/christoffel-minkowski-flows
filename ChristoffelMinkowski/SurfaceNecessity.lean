module

public import ChristoffelMinkowski.SurfaceMeasure
public import PaperLib.Geometry.Convex.ConvexJoin

/-!
# Nonconcentration for every Sᵢ with i < n

If an open hemisphere has no mass, extending a body in the
corresponding direction leaves its support unchanged almost
everywhere for Sᵢ. Equality in (1.5) excludes this possibility.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)}

theorem translate_of_support_eq (hi : i < n) (hK : Full K) (hKL : K ≤ L)
    (he : (fun u : Directions n => K.innerSupportFun u.val) =ᵐ[areaMeasure (n-i) K]
      fun u => L.innerSupportFun u.val) :
    ∃ x : Ambient n, K = x +ᵥ L := by
  have hL : Full L := Set.Nonempty.mono (interior_mono hKL) hK
  have heq : mixedQuermassintegral i K L = mixedQuermassintegral i K K := by
    rw [mixed_quermass_integral K L hi.le,mixed_quermass_integral K K hi.le,
      integral_congr_ae he]
  have hw := quermassintegralMixed_mono i hKL
  have hmin : ratio i K L = ratio i K K := by
    refine le_antisymm ?_ (ratio_min hi hK hL)
    rw [ratio,ratio,heq,mixedQuermassintegral_self]
    have hpos := quermassintegralMixed_pos_of_nonempty_interior i hK
    exact div_le_div_of_nonneg_left hpos.le (Real.rpow_pos_of_pos hpos _)
      (Real.rpow_le_rpow hpos.le hw (by positivity))
  have hq : quermassintegralMixed i K = quermassintegralMixed i L := by
    have hh := congrArg (· ^ (n+1-i)) hmin
    rw [ratio_pow hi,ratio_pow hi,heq,div_eq_div_iff
      (quermassintegralMixed_pos_of_nonempty_interior i hL).ne'
      (quermassintegralMixed_pos_of_nonempty_interior i hK).ne'] at hh
    exact mul_left_cancel₀ (pow_ne_zero _
      (mixedQuermassintegral_pos_of_nonempty_interior i hK hK).ne') hh
  exact isTranslateSet_coe_iff.mp
    (isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq (i := n+1-i)
      (by omega) (by omega) hL ((ratio_eq hi hK hL).mp hmin)
      (by rw [show n+1-(n+1-i) = i by omega,hq]))

theorem necessary_all (hi : i < n) (hK : Full K) :
    Balanced (areaMeasure (n-i) K) ∧ Hemispheres (areaMeasure (n-i) K) := by
  refine ⟨area_measure_balance K i, fun v => pos_iff_ne_zero.mpr fun hv => ?_⟩
  obtain ⟨x,hx,hxv⟩ := K.exists_mem_inner_eq_innerSupportFun v.val
  let L := K.convexJoin (ConvexBody.singleton (x + v.val))
  have hKL : K ≤ L := le_convexJoin_left _ _
  have he : (fun u : Directions n => K.innerSupportFun u.val) =ᵐ[areaMeasure (n-i) K]
      fun u => L.innerSupportFun u.val := by
    have hne : ∀ᵐ u : Directions n ∂areaMeasure (n-i) K, ⟪u.val,v.val⟫ ≤ 0 := by
      exact ae_iff.mpr (by simpa only [not_le] using hv)
    filter_upwards [hne] with u hu
    change K.innerSupportFun u.val = L.innerSupportFun u.val
    rw [show L = _ from rfl,innerSupportFun_convexJoin,innerSupportFun_singleton,
      inner_add_left,real_inner_comm u.val v.val,eq_comm,max_eq_left_iff]
    exact (add_le_of_nonpos_right hu).trans (inner_le_innerSupportFun _ hx)
  obtain ⟨z,hz⟩ := translate_of_support_eq hi hK hKL he
  have hind (u : Ambient n) : K.innerSupportFun u = ⟪z,u⟫ + L.innerSupportFun u :=
    (congrArg (fun M : ConvexBody (Ambient n) => M.innerSupportFun u) hz).trans
      (innerSupportFun_vadd _ _ _)
  have hlo : K.innerSupportFun (-v.val) ≤ L.innerSupportFun (-v.val) := by
    unfold L
    rw [innerSupportFun_convexJoin]
    exact le_max_left _ _
  have ha := hind (-v.val)
  rw [inner_neg_right] at ha
  have hb : K.innerSupportFun v.val + 1 ≤ L.innerSupportFun v.val := by
    unfold L
    rw [innerSupportFun_convexJoin,innerSupportFun_singleton,inner_add_left,hxv,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]
    exact le_max_right _ _
  linarith [hind v.val]

end ChristoffelMinkowski.Introduction
