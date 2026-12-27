module

public import ChristoffelMinkowski.AndrewsTimeSpatial

/-!
# Spatial interpolation for Lemma 6.2(ii) and (iii)

A centered difference eliminates the quadratic term of the expansion
of the radius. A one-sided difference of its gradient estimates the
second derivatives in arbitrary directions.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical


variable {n : ℕ} {u : Directions n} {v : Ambient n}
    {α B C d τ : ℝ} {f : Ambient n → ℝ}

theorem line_derivative (u : Directions n) (v : Ambient n) (r : ℝ) :
    HasDerivAt (fun s : ℝ => u.val + s • v) v r := by
  simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const v).const_add u.val

theorem Control.gradient_error (hf : Control f α B C) (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hd : d ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) d)
    (hv : ‖v‖ = 1) (h : 0 ≤ ⟪u.val,v⟫) :
    ‖fderiv ℝ f (u.val + τ • v) - fderiv ℝ f u.val -
      τ • fderiv ℝ (fderiv ℝ f) u.val v‖ ≤ (2 * C + 2 * B) * d ^ α * d := by
  let g (s : ℝ) := fderiv ℝ f (u.val + s • v) - s • fderiv ℝ (fderiv ℝ f) u.val v
  let D (s : ℝ) := (fderiv ℝ (fderiv ℝ f) (u.val + s • v) - fderiv ℝ (fderiv ℝ f) u.val) v
  have hn (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : 1 ≤ ‖u.val + s • v‖ :=
    outward (mul_nonneg hs.1 h)
  have hg (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : HasDerivAt g (D s) s := by
    have hh := hf.rays.smooth _ (norm_ne_zero_iff.mp (zero_lt_one.trans_le (hn s hs)).ne')
    have h₁ := (((hh.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (line_derivative u v s))
    have h₂ := (hasDerivAt_id' s).smul_const (fderiv ℝ (fderiv ℝ f) u.val v)
    rw [one_smul] at h₂
    exact h₁.sub h₂
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) : ‖D s‖ ≤ (2 * C + 2 * B) * d ^ α := by
    have he := hf.spatial_outward hα hB (hn s hs) hd
      ((step_norm u hv s).trans_le ((abs_of_nonneg hs.1).trans_le hs.2))
    exact (ContinuousLinearMap.le_of_opNorm_le _ he v).trans_eq (by rw [hv,mul_one])
  have hm := (convex_Icc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs => (hg s hs).hasDerivWithinAt) hb (left_mem_Icc.mpr hd.1) hτ
  have hd' := hd.1
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg hτ.1] at hm
  refine le_trans ?_ (hm.trans (mul_le_mul_of_nonneg_left hτ.2 (by positivity)))
  simp only [g,zero_smul,add_zero,sub_zero]
  rw [sub_right_comm]

theorem Control.gradient_error_apply (hf : Control f α B C) (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : d ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) d)
    (hv : ‖v‖ = 1) (h : 0 ≤ ⟪u.val,v⟫) :
    |fderiv ℝ f (u.val + τ • v) v - fderiv ℝ f u.val v -
      τ * fderiv ℝ (fderiv ℝ f) u.val v v| ≤ (2 * C + 2 * B) * d ^ α * d := by
  have he := ContinuousLinearMap.le_of_opNorm_le _
    (hf.gradient_error hα hB hC hd hτ hv h) v
  simpa only [sub_apply,smul_apply,smul_eq_mul,Real.norm_eq_abs,hv,mul_one] using he

theorem Control.centred_error (hf : Control f α B C) (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : d ∈ Icc (0:ℝ) 1) (hv : ‖v‖ = 1) (h : ⟪u.val,v⟫ = 0) :
    |f (u.val + d • v) - f (u.val + (-d) • v) - 2 * d * fderiv ℝ f u.val v| ≤
      2 * ((2 * C + 2 * B) * d ^ α * d) * d := by
  let g (s : ℝ) := f (u.val + s • v) - f (u.val + s • (-v)) - s * (2 * fderiv ℝ f u.val v)
  let D (s : ℝ) := fderiv ℝ f (u.val + s • v) v -
    fderiv ℝ f (u.val + s • (-v)) (-v) - 2 * fderiv ℝ f u.val v
  have h₀ : ⟪u.val,-v⟫ = 0 := by rw [inner_neg_right,h,neg_zero]
  have hg (s : ℝ) : HasDerivAt g (D s) s := by
    have h' (w : Ambient n) (hw : ⟪u.val,w⟫ = 0) :
        HasDerivAt (fun r : ℝ => f (u.val + r • w)) (fderiv ℝ f (u.val + s • w) w) s := by
      have hh := outward (u := u) (v := w) (τ := s) (by rw [hw,mul_zero])
      have hs := hf.rays.smooth _ (norm_ne_zero_iff.mp (zero_lt_one.trans_le hh).ne')
      exact (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (line_derivative u w s)
    have hm := (hasDerivAt_id' s).mul_const (2 * fderiv ℝ f u.val v)
    rw [one_mul] at hm
    exact ((h' v h).sub (h' (-v) h₀)).sub hm
  have hb (s : ℝ) (hs : s ∈ Icc (0:ℝ) d) :
      ‖D s‖ ≤ 2 * ((2 * C + 2 * B) * d ^ α * d) := by
    have hp := hf.gradient_error_apply hα hB hC hd hs hv h.ge
    have hm := hf.gradient_error_apply hα hB hC hd hs ((norm_neg v).trans hv) h₀.ge
    simp only [map_neg,neg_apply,neg_neg] at hm
    rw [Real.norm_eq_abs,abs_le]
    simp only [D,map_neg]
    constructor <;> linarith only [(abs_le.mp hp).1,(abs_le.mp hp).2,
      (abs_le.mp hm).1,(abs_le.mp hm).2]
  have hm := (convex_Icc 0 d).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hg s).hasDerivWithinAt) hb (left_mem_Icc.mpr hd.1) (right_mem_Icc.mpr hd.1)
  simpa only [g,zero_smul,add_zero,zero_mul,sub_self,sub_zero,Real.norm_eq_abs,
    abs_of_nonneg hd.1,smul_neg,neg_smul,neg_zero,mul_left_comm,mul_assoc] using hm

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
