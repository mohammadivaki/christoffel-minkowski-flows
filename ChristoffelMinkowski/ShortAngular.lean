module

public import ChristoffelMinkowski.ShortAverage
public import ChristoffelMinkowski.SphereTrace
import Mathlib.Tactic.Ring

/-!
# The linearized support equation under radial averaging

On the annulus add the radial second derivative to make the auxiliary
operator elliptic in all directions. After averaging, the additional
term is an integral of order zero.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Newton

variable {n : ℕ}

abbrev Bilinear (n : ℕ) := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ
abbrev Array (n : ℕ) := Fin (n+1) → Fin (n+1) → ℝ

def trace (A : Array n) := ∑ i, A i i

def contraction (A : Array n) : Bilinear n →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • ((ContinuousLinearMap.apply ℝ ℝ (axes n j)).comp
    (ContinuousLinearMap.apply ℝ (Ambient n →L[ℝ] ℝ) (axes n i)))

theorem contraction_apply (A : Array n) (H : Bilinear n) :
    contraction A H =
      ∑ i, ∑ j, A i j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp only [contraction, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul,axes,EuclideanSpace.basisFun_apply]

def angular (A : Array n) (s : Ambient n → ℝ) (x : Ambient n) :=
  contraction A (fderiv ℝ (fderiv ℝ s) x) + trace A * (s x - fderiv ℝ s x x)

def annular (A : Array n) (x : Ambient n) (r : ℝ) (v : Ambient n → ℝ) :=
  r ^ 2 * contraction A (fderiv ℝ (fderiv ℝ v) (r • x)) +
    trace A * (v (r • x) - r * fderiv ℝ v (r • x) x) +
    fderiv ℝ (fderiv ℝ v) (r • x) x x

theorem angular_average (A : Array n) {v : Ambient n → ℝ} (hv : ContDiff ℝ 2 v) (x : Ambient n) :
    (∫ r in (1:ℝ)..2, weight r * annular A x r v) =
      angular A (average weight v) x + average second v x := by
  let _ : NormedAddCommGroup (Bilinear n) := inferInstance
  have hw : ContDiff ℝ 1 weight := by unfold weight; fun_prop
  have hc := hv.continuous
  have h₁ := hv.fderiv_right (m := 1) (by decide)
  have hc₁ := h₁.continuous
  have hc₂ := (h₁.fderiv_right (m := 0) (by decide)).continuous
  have hwc := hw.continuous
  let h := fun r : ℝ => weight r * r * r
  have hh : Continuous h := by unfold h; fun_prop
  let u := fun r : ℝ => r • x
  have hu : Continuous u := continuous_id.smul continuous_const
  have hhi : Continuous (fun r : ℝ => h r • fderiv ℝ (fderiv ℝ v) (u r)) := hh.smul (hc₂.comp hu)
  have hi := Continuous.intervalIntegrable (E := Bilinear n) (μ := volume) hhi 1 2
  have hj : IntervalIntegrable (fun r : ℝ => (weight r * r) • fderiv ℝ v (u r))
      volume 1 2 := ((hwc.mul continuous_id).smul (hc₁.comp hu)).intervalIntegrable _ _
  let a := fun r => h r * contraction A (fderiv ℝ (fderiv ℝ v) (u r))
  let b := fun r => weight r * v (u r)
  let c := fun r => (weight r * r) * fderiv ℝ v (u r) x
  let d := fun r => weight r * fderiv ℝ (fderiv ℝ v) (u r) x x
  have ha : Continuous a := hh.mul ((contraction A).continuous.comp (hc₂.comp hu))
  have hb : Continuous b := hwc.mul (hc.comp hu)
  have hcc : Continuous c := (hwc.mul continuous_id).mul ((hc₁.comp hu).clm_apply continuous_const)
  have hd : Continuous d := hwc.mul (((hc₂.comp hu).clm_apply continuous_const).clm_apply
    continuous_const)
  have he (r) : weight r * annular A x r v = a r + trace A * (b r - c r) + d r := by
    unfold a b c d h u annular
    ring
  simp only [he]
  have ha' : Continuous (fun r => trace A * (b r - c r)) := continuous_const.mul (hb.sub hcc)
  have hab : Continuous (fun r => a r + trace A * (b r - c r)) := ha.add ha'
  rw [intervalIntegral.integral_add
    (hab.intervalIntegrable _ _)
    (hd.intervalIntegrable _ _),
    intervalIntegral.integral_add (ha.intervalIntegrable _ _)
      (ha'.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hb.intervalIntegrable _ _) (hcc.intervalIntegrable _ _)]
  rw [angular, average_fderiv hw (hv.of_le (by decide)), average_fderiv
    (show ContDiff ℝ 1 (fun r => weight r * r) from hw.mul contDiff_id) h₁,
    ← average_radial hv x]
  unfold average
  have hh₁ := ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) (contraction A) hi
  have hh₂ := ContinuousLinearMap.intervalIntegral_apply hj x
  simp only [map_smul,smul_apply,smul_eq_mul] at hh₁ hh₂
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hh₁ (congrArg (fun w => trace A *
    ((∫ r in (1:ℝ)..2, b r) - w)) hh₂.symm)) rfl

end ChristoffelMinkowski.Short
