module

public import ChristoffelMinkowski.CabreOscillation

/-!
# The interior Hölder seminorm

The radius available at a center x is its distance to the boundary.
Smoothness on the closed ball first implies finiteness of the weighted
seminorm. Its final bound will be independent of all derivatives of
order greater than two.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

variable {a : E n} {B θ : ℝ} (F : Frame n l L)

def margin (a : E n) (R : ℝ) (x : E n) := R - dist x a

theorem margin_pos (hx : x ∈ ball a R) : 0 < margin a R x :=
  sub_pos.mpr (mem_ball.mp hx)

theorem margin_le (a : E n) (R : ℝ) (x : E n) : margin a R x ≤ R :=
  sub_le_self _ dist_nonneg

theorem margin_subset (hr : r ≤ margin a R x) : closedBall x r ⊆ closedBall a R := by
  intro y hy
  rw [mem_closedBall]
  unfold margin at hr
  linarith [mem_closedBall.mp hy,dist_triangle y x a]

theorem margin_half (hr : r ≤ margin a R x) (hy : y ∈ closedBall x (r/2)) :
    margin a R x / 2 ≤ margin a R y := by
  unfold margin at *
  linarith [mem_closedBall.mp hy,dist_triangle y x a]

def Frame.Control (w : E n → ℝ) (a : E n) (R α D : ℝ) :=
  ∀ x ∈ ball a R, ∀ r ∈ Ioc (0:ℝ) (margin a R x),
    F.osc w x r ≤ D * (r / margin a R x) ^ α

theorem Frame.initial (hw : Supported (closedBall a R) l L K β w)
    (hR : R ≤ 1) (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ D : ℝ, 0 ≤ D ∧ F.Control w a R α D := by
  have hc := isCompact_closedBall a R
  have h₀ (i : Fin F.N) : ContinuousOn (fderiv ℝ (second w (F.γ i))) (closedBall a R) :=
    fun z hz => ((second_smooth (hw.smooth z hz) _).fderiv_right
      (m := 1) (by simp)).continuousAt.continuousWithinAt
  choose b hb using fun i => hc.exists_bound_of_continuousOn (h₀ i)
  let A := ∑ i, |b i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hb' (i : Fin F.N) (z) (hz : z ∈ closedBall a R) :
      ‖fderiv ℝ (second w (F.γ i)) z‖ ≤ A :=
    (hb i z hz).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |b i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))
  refine ⟨(F.N:ℝ) * (2*A),by positivity,?_⟩
  intro x hx r hr
  have hs := margin_subset hr.2
  have hd := margin_pos hx
  have ht := (margin_le a R x).trans hR
  have hr' : r ≤ (r/margin a R x)^α := by
    have h₁ := (div_le_one hd).mpr hr.2
    have h₂ := div_pos hr.1 hd
    exact (le_div_self hr.1.le hd ht).trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h₂ h₁ hα.2.le)
  rw [mul_assoc]
  apply F.osc_le (hw.mono hs) hr.1.le le_rfl
  intro i y hy z hz
  have hh := (convex_closedBall a R).norm_image_sub_le_of_norm_fderiv_le
    (fun q hq => (second_smooth (hw.smooth _ hq) (F.γ i)).differentiableAt (by simp))
    (hb' i) (hs hz) (hs hy)
  have he : ‖y-z‖ ≤ 2*r := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right y z x,mem_closedBall.mp hy,mem_closedBall.mp hz]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact hh.trans ((mul_le_mul_of_nonneg_left (he.trans (by linarith : 2*r ≤
    2*(r/margin a R x)^α)) hA).trans_eq (by ring))

theorem Frame.crude (hw : Supported (closedBall a R) l L K β w)
    (hb : Bounded (closedBall a R) B w) (hr : 0 < r) (hr' : r ≤ margin a R x) :
    F.osc w x r ≤ (F.N:ℝ) * (2 * B) := by
  have hs := margin_subset hr'
  apply F.osc_le (hw.mono hs) hr.le le_rfl
  intro i y hy z hz
  linarith [(abs_le.mp (hb y (hs hy) _ (F.unit i))).2,(abs_le.mp (hb z (hs hz) _ (F.unit i))).1]

theorem Frame.approx (hw : Supported (closedBall a R) l L K β w)
    (hα : 0 < α) (hD : 0 ≤ D) (hc : F.Control w a R α D)
    (hx : x ∈ ball a R) (hr : 0 < r) (hr' : r ≤ margin a R x)
    (hθ : θ ∈ Ioc (0:ℝ) (1/2)) :
    F.Approx w x r (θ*r) (D * ((2*θ)^α * (r/margin a R x)^α)) := by
  intro i y hy z hz
  have hd := margin_pos hx
  have ht := hθ.1
  have hm := margin_half hr' hy
  have hy' : 0 < margin a R y := by linarith
  have hr₁ : θ*r ≤ margin a R y := by nlinarith [hθ.2]
  have hr₂ := mul_pos ht hr
  have hh := hw.mono (margin_subset hr₁)
  have hh' := hc y (mem_ball.mpr (sub_pos.mp hy')) (θ*r) ⟨hr₂,hr₁⟩
  apply (F.pair hh le_rfl (mem_closedBall_self hr₂.le) hz i).trans (hh'.trans ?_)
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  apply mul_le_mul_of_nonneg_left _ hD
  apply Real.rpow_le_rpow (by positivity) _ hα.le
  rw [← mul_div_assoc,div_le_div_iff₀ hy' hd]
  linarith [mul_le_mul_of_nonneg_left hm hr₂.le]

end ChristoffelMinkowski.Cabre
