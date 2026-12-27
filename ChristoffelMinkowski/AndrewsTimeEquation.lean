module

public import ChristoffelMinkowski.AndrewsTimeSpatial
public import ChristoffelMinkowski.AndrewsTimeMatrix
import Mathlib.Tactic.FieldSimp

/-!
# Evolution of spatial increments on page 2388

Multiply the equation for the difference quotient by its step τ.
The Hessian term is the contraction of the difference of the two
Hessians in a fixed chart. We use the spatial estimate of Lemma 6.2(i)
and the ellipticity bounds along the segment of shape operators.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical


variable {n : ℕ} {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
    {G : Graph W z I} {e : BellmanChart.Basis n} {y : Directions n}
    {α B C l L b h t s τ : ℝ}

theorem shift (e : BellmanChart.Basis n) (y : Directions n) (i : Fin n) (τ : ℝ) :
    BellmanChart.point e y (τ • Continuation.direction i) = y.val + τ • e y i := by
  rw [BellmanChart.point,map_smul,BellmanChart.basis_direction]

theorem shift_value (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (ht : t ∈ I) (i : Fin n) (τ : ℝ) :
    G.ρ t (shifted (BellmanChart.map e) y i τ).val = G.ρ t (y.val + τ • e y i) := by
  rw [shifted,BellmanChart.value he hg ht,shift]

theorem difference_entry (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (ht : t ∈ I) (i j k : Fin n) (hτ : τ ≠ 0) :
    (τ • quotientHessian G (BellmanChart.map e) t y i τ) j k =
      (fderiv ℝ (fderiv ℝ (G.ρ t)) (y.val + τ • e y i) -
        fderiv ℝ (fderiv ℝ (G.ρ t)) y.val) (e y j) (e y k) := by
  let f := fun q => G.ρ t (BellmanChart.map e y q).val
  let a := τ • Continuation.direction i
  let g := fun q => f (q+a)
  have h₀ : ContDiffAt ℝ (2 : ℕ) f 0 := (BellmanChart.smooth he hg ht 0).of_le (by simp)
  have h₁ : ContDiffAt ℝ (2 : ℕ) g 0 := by
    exact ((BellmanChart.smooth he hg ht (0+a)).comp (f := fun q => q+a) 0
      (contDiffAt_id.add contDiffAt_const)).of_le (by simp)
  have h₂ : (fun q => (g q - f q) / τ) = τ⁻¹ • (g - f) := by
    funext q
    simp [div_eq_mul_inv,mul_comm]
  have h₃ (x) : iteratedFDeriv ℝ 2 f x ![Continuation.direction j,Continuation.direction k] =
      fderiv ℝ (fderiv ℝ (G.ρ t)) (BellmanChart.point e y x) (e y j) (e y k) :=
    BellmanChart.hessian he hg ht x j k
  change τ * iteratedFDeriv ℝ 2 (fun q => (g q - f q) / τ) 0
    ![Continuation.direction j,Continuation.direction k] = _
  rw [h₂,iteratedFDeriv_const_smul_apply (f := g - f) (h₁.sub h₀),iteratedFDeriv_sub_apply h₁ h₀]
  unfold g
  rw [iteratedFDeriv_comp_add_right 2 a,zero_add]
  simp only [smul_apply,sub_apply,smul_eq_mul,h₃,a,shift,BellmanChart.point_zero,
    mul_inv_cancel_left₀ hτ]

def rate (n : ℕ) (L b B C : ℝ) := n * (n * ((2 * C + 2 * B) * |L|)) + b

theorem hessian_increment (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (ht : t ∈ I) (i : Fin n) (hτ : 0 < |τ|) (hτ' : |τ| ≤ 1) (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hf : Control (G.ρ t) α B C) (hl : 0 < l)
    {A : Mat n →L[ℝ] ℝ}
    (hA : ∀ q : Fin n → ℝ, A (rankOne q) ∈ Icc (l * ∑ j, q j ^ 2) (L * ∑ j, q j ^ 2)) :
    |τ * A (quotientHessian G (BellmanChart.map e) t y i τ)| ≤
      n * (n * (((2 * C + 2 * B) * |τ| ^ α) * |L|)) := by
  let x := y.val + τ • e y i
  have hx : 1 ≤ ‖x‖ := outward (by rw [he.normal,mul_zero])
  have hs := (hf.rays.smooth x (norm_ne_zero_iff.mp
    (zero_lt_one.trans_le hx).ne')).isSymmSndFDerivAt (by simp)
  have hs' := (G.smooth t ht y).isSymmSndFDerivAt (by simp)
  rw [← smul_eq_mul,← map_smul]
  apply matrix_bound hl hA
  · intro j k
    rw [difference_entry he hg ht _ _ _ (abs_pos.mp hτ),
      difference_entry he hg ht _ _ _ (abs_pos.mp hτ)]
    simp only [sub_apply]
    rw [hs (e y j) (e y k),hs' (e y j) (e y k)]
  · intro j k
    rw [difference_entry he hg ht _ _ _ (abs_pos.mp hτ),← Real.norm_eq_abs]
    have hb := hf.spatial_outward hα hB hx ⟨hτ.le,hτ'⟩ (step_norm y (he.norm_dir i) τ).le
    have hu := ContinuousLinearMap.le_of_opNorm_le _ hb (e y j)
    rw [he.norm_dir,mul_one] at hu
    exact (ContinuousLinearMap.le_of_opNorm_le _ hu (e y k)).trans_eq (by rw [he.norm_dir,mul_one])

theorem step_rate (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (ht : t ∈ I) (i : Fin n) (hτ : 0 < |τ|) (hτ' : |τ| ≤ 1) (hτ'' : |τ| < h)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hf : Control (G.ρ t) α B C) (hl : 0 < l)
    (hd : DifferenceEquation G (BellmanChart.map e) l L b h) :
    ∃ a : ℝ, HasDerivAt (fun r => G.ρ r (shifted (BellmanChart.map e) y i τ).val -
      G.ρ r y.val) a t ∧ |a| ≤ rate n L b B C * |τ| ^ α := by
  obtain ⟨A,c,hA,hc,hc'⟩ := hd t ht y i τ hτ hτ''
  refine ⟨_,(hc'.const_mul τ).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_),?_⟩
  · dsimp
    rw [mul_div_cancel₀ _ (abs_pos.mp hτ)]
  · rw [mul_add]
    have h₀ : |τ * c| ≤ |τ| ^ α * b := by
      rw [abs_mul]
      exact mul_le_mul (power_small hα ⟨hτ.le,hτ'⟩) hc (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add
      (hessian_increment he hg ht i hτ hτ' hα hB hf hl hA) h₀).trans_eq ?_)
    unfold rate
    ring

theorem step_time (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (hI : Convex ℝ I) (ht : t ∈ I) (hs : s ∈ I) (i : Fin n) (hτ : 0 < |τ|)
    (hτ' : |τ| ≤ 1) (hτ'' : |τ| < h) (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (hf : ∀ r ∈ I, Control (G.ρ r) α B C) (hl : 0 < l)
    (hd : DifferenceEquation G (BellmanChart.map e) l L b h) :
    |(G.ρ t (y.val + τ • e y i) - G.ρ t y.val) -
      (G.ρ s (y.val + τ • e y i) - G.ρ s y.val)| ≤ rate n L b B C * |τ| ^ α * |t - s| := by
  let f (r : ℝ) := G.ρ r (shifted (BellmanChart.map e) y i τ).val - G.ρ r y.val
  have hh (r) (hr : r ∈ I) : HasDerivAt f (deriv f r) r ∧
      ‖deriv f r‖ ≤ rate n L b B C * |τ| ^ α := by
    obtain ⟨a,ha,ha'⟩ := step_rate he hg hr i hτ hτ' hτ'' hα hB (hf r hr) hl hd
    have ha₀ : HasDerivAt f a r := ha
    rw [ha₀.deriv,Real.norm_eq_abs]
    exact ⟨ha,ha'⟩
  have hm := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (hh r hr).1.hasDerivWithinAt) (fun r hr => (hh r hr).2) hs ht
  simpa only [Real.norm_eq_abs,f,shift_value he hg ht,shift_value he hg hs] using hm

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
