module

public import ChristoffelMinkowski.Sphere
public import ChristoffelMinkowski.Quermass
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

/-!
# The minimum in (1.5)

We index W by the number i of unit balls. Its degree in the body
is n + 1 − i. Thus the corresponding area measure in the convention
of ConvexBody.areaMeasure has index n − i.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise

namespace ChristoffelMinkowski.Introduction

open Spherical

variable {n i : ℕ} {K L : ConvexBody (Ambient n)}
    {μ : Measure (Directions n)}

/-- The objective in (1.5). -/
def ratio (i : ℕ) (K L : ConvexBody (Ambient n)) : ℝ :=
  mixedQuermassintegral i K L /
    quermassintegralMixed i L ^ (1 / ((n+1-i : ℕ) : ℝ))

/-- The functional introduced after (1.6). -/
def energy (i : ℕ) (μ : Measure (Directions n)) (L : ConvexBody (Ambient n)) : ℝ :=
  (∫ u : Directions n, L.innerSupportFun u.val ∂μ) /
    quermassintegralMixed i L ^ (1 / ((n+1-i : ℕ) : ℝ))

/-- All bodies considered in (1.5) have nonempty interior. -/
def Full (K : ConvexBody (Ambient n)) : Prop :=
  (interior (K : Set (Ambient n))).Nonempty

theorem ratio_pos (i : ℕ) (hK : Full K) (hL : Full L) :
    0 < ratio i K L :=
  div_pos (mixedQuermassintegral_pos_of_nonempty_interior i hK hL)
    (Real.rpow_pos_of_pos (quermassintegralMixed_pos_of_nonempty_interior i hL) _)

theorem ratio_pow (hi : i < n) (K : ConvexBody (Ambient n)) (L : ConvexBody (Ambient n)) :
    ratio i K L ^ (n+1-i) =
      mixedQuermassintegral i K L ^ (n+1-i) / quermassintegralMixed i L := by
  have hd : n + 1 - i ≠ 0 := by omega
  rw [ratio,div_pow,one_div,Real.rpow_inv_natCast_pow
    (quermassintegralMixed_nonneg _ _) hd]

theorem ratio_self_pow (hi : i < n) (hK : Full K) :
    ratio i K K ^ (n+1-i) = quermassintegralMixed i K ^ (n-i) := by
  rw [ratio_pow hi K K,mixedQuermassintegral_self,show n + 1 - i = n - i + 1 by omega,
    pow_succ, mul_div_cancel_right₀ _ (quermassintegralMixed_pos_of_nonempty_interior i hK).ne']


/-- The comparison in (1.5). -/
theorem ratio_min (hi : i < n) (hK : Full K) (hL : Full L) :
    ratio i K K ≤ ratio i K L := by
  have h := quermassintegralMixed_genMinkowski (i := n+1-i) (by omega) (by omega) K L
  rw [show n+1-(n+1-i) = i by omega, show n+1-i-1 = n-i by omega] at h
  apply le_of_pow_le_pow_left₀ (n := n+1-i) (by omega) (ratio_pos i hK hL).le
  rw [ratio_self_pow hi hK,ratio_pow hi K L,le_div_iff₀
    (quermassintegralMixed_pos_of_nonempty_interior i hL)]
  exact h

theorem ratio_eq (hi : i < n) (hK : Full K) (hL : Full L) :
    ratio i K L = ratio i K K ↔
      PaperLib.Convex.IsHomotheticSet (K : Set (Ambient n)) (L : Set (Ambient n)) := by
  have h := quermassintegralMixed_genMinkowski_eq_iff (i := n+1-i) (by omega) (by omega) hK hL
  rw [show n+1-(n+1-i) = i by omega, show n+1-i-1 = n-i by omega] at h
  rw [← h, ← div_eq_iff (quermassintegralMixed_pos_of_nonempty_interior i hL).ne',
    ← ratio_pow hi K L, ← ratio_self_pow hi hK]
  exact ⟨fun h => congrArg (· ^ (n + 1 - i)) h, fun h =>
    le_antisymm (le_of_pow_le_pow_left₀ (n := n+1-i) (by omega)
      (ratio_pos i hK hK).le h.le) (ratio_min hi hK hL)⟩

/-- Formula (1.5), including the characterization of all minimizers. -/
theorem minimum_1_5 (hi : i < n) (hK : Full K) :
    IsMinOn (ratio i K) {L | Full L} K ∧
      ∀ L, Full L → (IsMinOn (ratio i K) {L | Full L} L ↔
        PaperLib.Convex.IsHomotheticSet (K : Set (Ambient n)) (L : Set (Ambient n))) := by
  refine ⟨isMinOn_iff.mpr fun L hL => ratio_min hi hK hL,fun L hL => ?_⟩
  rw [← ratio_eq hi hK hL,isMinOn_iff]
  exact ⟨fun h => le_antisymm (h K hK) (ratio_min hi hK hL),
    fun h M hM => h.le.trans (ratio_min hi hK hM)⟩

theorem energy_of_solution (hi : i ≤ n) (he : areaMeasure (n-i) K = μ)
    (L : ConvexBody (Ambient n)) :
    energy i μ L = ((n:ℝ)+1) * ratio i K L := by
  rw [energy,ratio,mixed_quermass_integral K L hi,he,← mul_div_assoc,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0),one_mul]

/-- Every solution minimizes the functional over all bodies with interior. -/
theorem energy_minimum (hi : i < n) (hK : Full K) (he : areaMeasure (n-i) K = μ) :
    IsMinOn (energy i μ) {L | Full L} K ∧
      ∀ L, Full L → (IsMinOn (energy i μ) {L | Full L} L ↔
        PaperLib.Convex.IsHomotheticSet (K : Set (Ambient n)) (L : Set (Ambient n))) := by
  have hh (L) :
      IsMinOn (energy i μ) {M | Full M} L ↔ IsMinOn (ratio i K) {M | Full M} L := by
    simp only [isMinOn_iff,energy_of_solution hi.le he,
      mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ)+1)]
  exact ⟨(hh K).mpr (minimum_1_5 hi hK).1,fun L hL =>
    (hh L).trans ((minimum_1_5 hi hK).2 L hL)⟩

/-- Uniqueness up to translation for every index 0 ≤ i < n. -/
theorem solution_translate (hi : i < n) (hK : Full K) (hL : Full L)
    (he : areaMeasure (n-i) K = areaMeasure (n-i) L) :
    ∃ x : Ambient n, K = x +ᵥ L := by
  have h := energy_minimum hi hK he
  have h' := (energy_minimum hi hL rfl).1
  have hom := (h.2 L hL).mp h'
  have ee := le_antisymm (isMinOn_iff.mp h.1 L hL) (isMinOn_iff.mp h' K hK)
  rw [energy_of_solution hi.le he K, energy_of_solution hi.le (K := L) rfl L] at ee
  have hr := mul_left_cancel₀ (by positivity : (n:ℝ)+1 ≠ 0) ee
  have hw := congrArg (· ^ (n+1-i)) hr
  rw [ratio_self_pow hi hK,ratio_self_pow hi hL] at hw
  have hwe := (pow_left_inj₀ (quermassintegralMixed_nonneg i K)
    (quermassintegralMixed_nonneg i L) (by omega : n-i ≠ 0)).mp hw
  exact isTranslateSet_coe_iff.mp
    (isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq (i := n+1-i)
      (by omega) (by omega) hL hom (by rw [show n+1-(n+1-i) = i by omega,hwe]))

end ChristoffelMinkowski.Introduction
