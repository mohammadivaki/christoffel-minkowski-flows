module

public import ChristoffelMinkowski.AndrewsTimeEquation
public import ChristoffelMinkowski.AndrewsTimeInterpolation

/-!
# Lemma 6.2(ii) for a short time difference

For the step d equal to the square root of the time difference,
the errors in the centered spatial difference are of the same order
as the two time increments estimated by the difference quotient equation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical


variable {n : ℕ} {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
    {G : Graph W z I} {e : BellmanChart.Basis n} {y : Directions n}
    {α B C l L b h t s d M : ℝ}

theorem components (he : Newton.Frame y.val (e y))
    {p : Ambient n →L[ℝ] ℝ} (hp : p y.val = 0)
    (hM : 0 ≤ M) (hb : ∀ i, |p (e y i)| ≤ M) : ‖p‖ ≤ n * M := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have he' : p v = ∑ i, ⟪e y i,v⟫ * p (e y i) := by
    have hh := congrArg p (he.expansion v)
    simpa only [Newton.project,map_sum,map_smul,smul_eq_mul,map_sub,hp,mul_zero,
      sub_zero] using hh.symm
  rw [Real.norm_eq_abs,he']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi (i) : |⟪e y i,v⟫ * p (e y i)| ≤ M := by
    have hc : |⟪e y i,v⟫| ≤ 1 :=
      (abs_real_inner_le_norm _ _).trans_eq (by rw [he.norm_dir,hv,one_mul])
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i

theorem centred_time (he : Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (hI : Convex ℝ I) (ht : t ∈ I) (hs : s ∈ I) (i : Fin n)
    (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d < h) (hd'' : |t - s| = d ^ 2)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hf : ∀ r ∈ I, Control (G.ρ r) α B C) (hl : 0 < l)
    (heq : DifferenceEquation G (BellmanChart.map e) l L b h) :
    |fderiv ℝ (G.ρ t) y.val (e y i) - fderiv ℝ (G.ρ s) y.val (e y i)| ≤
      (2 * (2 * C + 2 * B) + rate n L b B C) * d ^ α * d := by
  have hd₀ := hd.1
  have h₁ := (hf t ht).centred_error hα hB hC (Ioc_subset_Icc_self hd)
    (he.norm_dir i) (he.normal i)
  have h₂ := (hf s hs).centred_error hα hB hC (Ioc_subset_Icc_self hd)
    (he.norm_dir i) (he.normal i)
  have hp := step_time he hg hI ht hs i (τ := d)
    (by rwa [abs_of_pos hd₀]) (by rw [abs_of_pos hd₀]; exact hd.2)
    (by rwa [abs_of_pos hd₀]) hα hB hf hl heq
  have hm := step_time he hg hI ht hs i (τ := -d)
    (by rwa [abs_neg,abs_of_pos hd₀]) (by rw [abs_neg,abs_of_pos hd₀]; exact hd.2)
    (by rwa [abs_neg,abs_of_pos hd₀]) hα hB hf hl heq
  rw [abs_of_pos hd₀,hd''] at hp
  rw [abs_neg,abs_of_pos hd₀,hd''] at hm
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hd₀ <;>
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,
      (abs_le.mp hp).1,(abs_le.mp hp).2,(abs_le.mp hm).1,(abs_le.mp hm).2]


def gradientBound (n : ℕ) (L b B C : ℝ) :=
  n * (2 * (2 * C + 2 * B) + rate n L b B C)

theorem gradientBound_nonneg (n : ℕ) (L : ℝ) (hb : 0 ≤ b) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    0 ≤ gradientBound n L b B C := by unfold gradientBound rate; positivity

theorem gradient_sphere (he : ∀ y : Directions n, Newton.Frame y.val (e y)) (hg : G.RadiallyConstant)
    (hI : Convex ℝ I) (ht : t ∈ I) (hs : s ∈ I) (y : Directions n)
    (hd : d ∈ Ioc (0:ℝ) 1) (hd' : d < h) (hd'' : |t - s| = d ^ 2)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hf : ∀ r ∈ I, Control (G.ρ r) α B C) (hl : 0 < l)
    (heq : DifferenceEquation G (BellmanChart.map e) l L b h) :
    ‖fderiv ℝ (G.ρ t) y.val - fderiv ℝ (G.ρ s) y.val‖ ≤ gradientBound n L b B C * d ^ α * d := by
  have hd₀ := hd.1
  rw [gradientBound,mul_assoc,mul_assoc]
  apply components (he y)
  · have hy : y.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
    rw [sub_apply,(hf t ht).rays.radial hy,(hf s hs).rays.radial hy,sub_self]
  · unfold rate
    positivity
  · intro i
    rw [← mul_assoc,sub_apply]
    exact centred_time (he y) hg hI ht hs i hd hd' hd'' hα hB hC hf hl heq

theorem gradient_outside {f g : Ambient n → ℝ} (hf : OnRays f) (hg : OnRays g)
    (h : ∀ y : Directions n, ‖fderiv ℝ f y.val - fderiv ℝ g y.val‖ ≤ M)
    {x : Ambient n} (hx : 1 ≤ ‖x‖) : ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ M := by
  let y := directionOf x
  have hp := zero_lt_one.trans_le hx
  have hy : y.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : fderiv ℝ f x - fderiv ℝ g x = ‖x‖⁻¹ • (fderiv ℝ f y.val - fderiv ℝ g y.val) := by
    have h₁ := hf.first hy hp
    have h₂ := hg.first hy hp
    rw [norm_smul_directionOf] at h₁ h₂
    rw [h₁,h₂,smul_sub]
  rw [he]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)).trans (h y)

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
