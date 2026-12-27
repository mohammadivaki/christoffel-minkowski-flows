module

public import ChristoffelMinkowski.PaperAreaNormalization

/-!
# The dilation for (1.1) in terms of the preserved quermassintegral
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

/-- The centroid commutes with positive dilations. -/
theorem centroid_smul (ha : 0 < a) (A : Set (Ambient n)) :
    centroid (a • A) = a • centroid A := by
  let d := Module.finrank ℝ (Ambient n)
  have hc : volume.real A = (a^d)⁻¹ * volume.real (a • A) := by
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      Measure.setIntegral_comp_smul_of_pos volume (fun _ : Ambient n => (1:ℝ)) A ha
  have he : a • (∫ x in A, x ∂volume) = (a^d)⁻¹ • ∫ x in a • A, x ∂volume := by
    rw [← integral_smul]
    exact Measure.setIntegral_comp_smul_of_pos volume (fun x : Ambient n => x) A ha
  rw [centroid,centroid,smul_comm a,he,smul_smul,hc,mul_inv,inv_inv,
    mul_right_comm, mul_inv_cancel₀ (pow_ne_zero d ha.ne'),one_mul]

/-- At fixed centroid, (6.6) and (1.1) differ by precisely the
homothety of ratio γ to the power −1/k. -/
theorem body_dilation (hk : 0 < k) (hkn : k ≤ n) (hg : 0 < γ) (hK : Full K) (hL : Full L)
    (hz : centroid (K : Set (Ambient n)) = 0) (hz' : centroid (L : Set (Ambient n)) = 0)
    (he : areaMeasure k K = prescribedMeasure k φ)
    (hf : areaMeasure k L = prescribedMeasure k (fun u => γ * φ u)) :
    K = (γ ^ (-(1:ℝ)/k)) • L := by
  have ha := Real.rpow_pos_of_pos hg (-(1:ℝ)/k)
  refine centered_unique hk hkn hK (hL.smul ha) ?_ ?_
  · rw [coe_smul,centroid_smul ha,hz,hz',smul_zero]
  · rw [he,measure_dilate hkn ha hf,← Real.rpow_mul_natCast hg.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne'),Real.rpow_neg_one]
    simp only [inv_mul_cancel_left₀ hg.ne']

/-- The dilation can equally be read off from the quotient of
$W_{n-k}$ of the solution of (1.1) by $W_{n-k}$ of the limit. -/
theorem dilation_ratio (hk : 0 < k) (hkn : k ≤ n) (hg : 0 < γ) (hK : Full K) (hL : Full L)
    (hz : centroid (K : Set (Ambient n)) = 0) (hz' : centroid (L : Set (Ambient n)) = 0)
    (he : areaMeasure k K = prescribedMeasure k φ)
    (hf : areaMeasure k L = prescribedMeasure k (fun u => γ * φ u)) :
    γ ^ (-(1:ℝ)/k) =
      (quermassintegralMixed (n-k) K / quermassintegralMixed (n-k) L) ^ (1 / ((k:ℝ)+1)) ∧
    γ = (quermassintegralMixed (n-k) L / quermassintegralMixed (n-k) K) ^
      ((k:ℝ) / ((k:ℝ)+1)) ∧
    (γ = 1 ↔ quermassintegralMixed (n-k) K = quermassintegralMixed (n-k) L) := by
  have ha := Real.rpow_pos_of_pos hg (-(1:ℝ)/k)
  have hl := quermassintegralMixed_pos_of_nonempty_interior (n-k) hL
  have hd := body_dilation hk hkn hg hK hL hz hz' he hf
  have hq : quermassintegralMixed (n-k) K / quermassintegralMixed (n-k) L =
      (γ ^ (-(1:ℝ)/k)) ^ (k+1) := by
    rw [hd,quermassintegralMixed_smul (by omega) ha.le,mul_div_cancel_right₀ _ hl.ne',
      show n + 1 - (n-k) = k+1 by omega]
  have hr : γ = (quermassintegralMixed (n-k) L / quermassintegralMixed (n-k) K) ^
      ((k:ℝ) / ((k:ℝ)+1)) := by
    have hc : (0:ℝ) < k := Nat.cast_pos.mpr hk
    rw [← inv_div, hq, Real.inv_rpow (pow_nonneg ha.le _),← Real.rpow_mul_natCast hg.le,
      ← Real.rpow_mul hg.le, Nat.cast_add,Nat.cast_one]
    rw [show -(1:ℝ) / k * ((k:ℝ)+1) * ((k:ℝ) / ((k:ℝ)+1)) = -1 by field_simp,
      Real.rpow_neg_one,inv_inv]
  refine ⟨?_,hr,?_⟩
  · rw [hq,one_div,show (k : ℝ) + 1 = ((k+1:ℕ) : ℝ) by simp]
    exact (Real.pow_rpow_inv_natCast ha.le (Nat.succ_ne_zero k)).symm
  constructor
  · rintro rfl
    rw [Real.one_rpow,one_smul] at hd
    rw [hd]
  · intro h
    rw [hr,h,div_self hl.ne',Real.one_rpow]

end ChristoffelMinkowski.Paper

