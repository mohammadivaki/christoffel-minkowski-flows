module

public import ChristoffelMinkowski.BellmanChart
public import ChristoffelMinkowski.RoundSymbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial estimates for the radial function in Lemma 6.2

In the chart based on the affine tangent plane, the points at which
we evaluate the homogeneous extension have norm at least one.
We first transfer the spatial estimate of part (i) to these points.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.AndrewsTime
open Spherical


variable {n : ℕ} {u : Directions n} {v x : Ambient n}
    {α B C d τ : ℝ} {f g : Ambient n → ℝ}

theorem dist_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f g : Ambient n → F) (x y : Ambient n) :
    dist (iteratedFDeriv ℝ (m + 1) f x) (iteratedFDeriv ℝ (m + 1) g y) =
      dist (iteratedFDeriv ℝ m (fderiv ℝ f) x) (iteratedFDeriv ℝ m (fderiv ℝ g) y) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact (continuousMultilinearCurryRightEquiv' ℝ m (Ambient n) F).symm.isometry.dist_eq _ _

theorem dist_first {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : Ambient n → F) (x y : Ambient n) :
    dist (iteratedFDeriv ℝ 1 f x) (iteratedFDeriv ℝ 1 g y) =
      ‖fderiv ℝ f x - fderiv ℝ g y‖ := by
  rw [dist_succ 0]
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem dist_second (f g : Ambient n → ℝ) (x y : Ambient n) :
    dist (iteratedFDeriv ℝ 2 f x) (iteratedFDeriv ℝ 2 g y) =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) y‖ := by
  rw [dist_succ 1,dist_first]

structure Control (f : Ambient n → ℝ) (α B C : ℝ) : Prop where
  rays : OnRays f
  first : ∀ u : Directions n, ‖fderiv ℝ f u.val‖ ≤ C
  second : ∀ u : Directions n, ‖fderiv ℝ (fderiv ℝ f) u.val‖ ≤ C
  spatial : ∀ u y : Directions n,
    ‖fderiv ℝ (fderiv ℝ f) u.val - fderiv ℝ (fderiv ℝ f) y.val‖ ≤ B * dist u y ^ α

theorem control_of_graph {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
    {G : Graph W z I} {t : ℝ} (hg : G.RadiallyConstant) (ht : t ∈ I)
    (hj : UniformJets G I 2 C) (hs : Spatial I α B (G.jet 2)) :
    Control (G.ρ t) α B C := by
  refine ⟨onRays hg ht,fun y => ?_,fun y => ?_,fun y w => ?_⟩
  · simpa only [Graph.jet,norm_iteratedFDeriv_one] using hj 1 (by decide) t ht y
  · have hh := hj 2 le_rfl t ht y
    rwa [Graph.jet,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hh
  · rw [← dist_second]
    exact hs t ht y w

theorem outward (h : 0 ≤ τ * ⟪u.val,v⟫) : 1 ≤ ‖u.val + τ • v‖ := by
  have hh := real_inner_le_norm u.val (u.val + τ • v)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_mul,one_pow] at hh
  exact (le_add_of_nonneg_right h).trans hh

theorem step_norm (u : Directions n) (hv : ‖v‖ = 1) (τ : ℝ) :
    ‖u.val + τ • v - u.val‖ = |τ| := by
  rw [add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs]

theorem radial_dist (hx : 1 ≤ ‖x‖) (u : Directions n) :
    dist (directionOf x) u ≤ 2 * ‖x - u.val‖ := by
  let y := directionOf x
  have hh : ‖y.val - x‖ = ‖x‖ - 1 := by
    have hc : y.val - x = (1 - ‖x‖) • y.val := by
      rw [sub_smul,one_smul,norm_smul_directionOf]
    rw [hc,norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hx)]
  have he := abs_norm_sub_norm_le x u.val
  rw [norm_eq_of_mem_sphere,abs_of_nonneg (sub_nonneg.mpr hx)] at he
  change dist y.val u.val ≤ _
  rw [dist_eq_norm,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add (hh.trans_le he) le_rfl)

theorem radial_weight (hx : 1 ≤ ‖x‖) (u : Directions n) :
    |‖x‖⁻¹ ^ 2 - 1| ≤ 2 * ‖x - u.val‖ := by
  have h₀ := zero_lt_one.trans_le hx
  have h₁ : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
  have h₂ : ‖x‖⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr h₀.le) h₁
  have h₃ : 1 - ‖x‖⁻¹ ≤ ‖x‖ - 1 := by
    have hh := div_le_self (sub_nonneg.mpr hx) hx
    rwa [sub_div,div_self h₀.ne',one_div] at hh
  have he := abs_norm_sub_norm_le x u.val
  rw [norm_eq_of_mem_sphere,abs_of_nonneg (sub_nonneg.mpr hx)] at he
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₂)]
  nlinarith [sq_nonneg (1 - ‖x‖⁻¹)]


theorem power_small (hα : α ∈ Ioo (0:ℝ) 1) (hd : d ∈ Icc (0:ℝ) 1) :
    d ≤ d ^ α := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge' hd.1 hd.2 hα.1.le hα.2.le

theorem scalar_dist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (a : E) :
    ‖r • a - a‖ = |r - 1| * ‖a‖ := by
  have hh : r • a - a = (r - 1) • a := by rw [sub_smul,one_smul]
  rw [hh,norm_smul,Real.norm_eq_abs]

theorem Control.spatial_outward (hf : Control f α B C) (hα : α ∈ Ioo (0:ℝ) 1)
    (hB : 0 ≤ B) (hx : 1 ≤ ‖x‖) (hd : d ∈ Icc (0:ℝ) 1)
    (hxd : ‖x - u.val‖ ≤ d) :
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) u.val‖ ≤ (2 * C + 2 * B) * d ^ α := by
  let y := directionOf x
  have hp := zero_lt_one.trans_le hx
  have he : fderiv ℝ (fderiv ℝ f) x = ‖x‖⁻¹ ^ 2 • fderiv ℝ (fderiv ℝ f) y.val := by
    ext v w
    have hh := hf.rays.second (x := y.val) (norm_ne_zero_iff.mp (by simp)) hp v w
    rw [norm_smul_directionOf] at hh
    exact hh
  have hw : |‖x‖⁻¹ ^ 2 - 1| ≤ 2 * d ^ α :=
    (radial_weight hx u).trans (mul_le_mul_of_nonneg_left
      (hxd.trans (power_small hα hd)) zero_le_two)
  have hy : dist y u ≤ 2 * d :=
    (radial_dist hx u).trans (mul_le_mul_of_nonneg_left hxd zero_le_two)
  have hs : dist y u ^ α ≤ 2 * d ^ α := by
    refine (Real.rpow_le_rpow dist_nonneg hy hα.1.le).trans ?_
    rw [Real.mul_rpow zero_le_two hd.1]
    have h₂ : (2:ℝ) ^ α ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by norm_num : (1:ℝ) ≤ 2) hα.2.le
    exact mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hd.1 _)
  rw [he,add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (fderiv ℝ f) y.val) _).trans
    (add_le_add ?_ ?_)
  · exact (scalar_dist (‖x‖⁻¹ ^ 2) (fderiv ℝ (fderiv ℝ f) y.val)).trans_le
      ((mul_le_mul hw (hf.second y) (norm_nonneg (fderiv ℝ (fderiv ℝ f) y.val))
        ((abs_nonneg _).trans hw)).trans_eq (by ring))
  · exact ((hf.spatial y u).trans (mul_le_mul_of_nonneg_left hs hB)).trans_eq (by ring)

end ChristoffelMinkowski.Continuation.Radial.AndrewsTime
