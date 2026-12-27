module

public import ChristoffelMinkowski.RadiusLimit
public import ChristoffelMinkowski.Sphere
public import ChristoffelMinkowski.SupportCriterion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Width comparison in Lemma 4.2

We prove the width estimate used from [And94a, Theorem 5.1] by restricting
the support function to two-spheres. In polar coordinates θ, t about the
direction u, write g for this restriction and R, T for the values of the
support Hessian in the meridional and transverse unit directions. Set
P = g cos θ − g_θ sin θ. Then P_θ = −R sin θ and
g_tt + g = T sin² θ + P cos θ. The pinching εT ≤ R implies

  g_tt + g ≤ ∂_θ ((sin θ − 1 − 1/ε) P).

Integration in θ bounds the right hand side by (1 + 1/ε) times the width
in direction u. Integration against sin t over a half turn recovers the
sum of the support functions on two opposite meridians. Supporting points
on the equator bound this last integral from below.
-/

public section
noncomputable section

open MeasureTheory Set Real Metric
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Homotopy WeakLimit

variable {n : ℕ} {ε : ℝ} (B : WeakLimit.Support (Ambient n) n)

/-- The principal curvature pinching extends to arbitrary pairs of unit
tangent vectors, without an orthogonality requirement between them. -/
theorem radius_pinching (hs : B.Strict) (hε : 0 < ε)
    (hp : ∀ u i, ε * (∑ j, (B.radii u j)⁻¹) ≤ (B.radii u i)⁻¹)
    (u v w : Directions n) (hv : ⟪u.val, v.val⟫ = 0) (hw : ⟪u.val, w.val⟫ = 0) :
    ε * radius B.s u v.val ≤ radius B.s u w.val := by
  obtain ⟨e, he⟩ := B.principal u
  rw [radius_unique (hasRadius_ambient u v hv (B.smooth u)) (he v hv),
      radius_unique (hasRadius_ambient u w hw (B.smooth u)) (he w hw)]
  have sum (x : Directions n) (hx : ⟪u.val, x.val⟫ = 0) :
      ∑ i, ⟪e i, tangent u x hx⟫ ^ 2 = 1 := by
    rw [e.sum_sq_inner_right, show ‖tangent u x hx‖ = 1 from norm_eq_of_mem_sphere x,
      one_pow]
  let a := ε * ∑ i, B.radii u i * ⟪e i, tangent u v hv⟫ ^ 2
  have ha (j : Fin n) : a ≤ B.radii u j := calc
    a = ∑ i, ε * B.radii u i * ⟪e i, tangent u v hv⟫ ^ 2 := by
      simp only [a, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, B.radii u j * ⟪e i, tangent u v hv⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (radii_pinching (hs u) hε (hp u) i j) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, sum, mul_one]
  calc
    a = ∑ i, a * ⟪e i, tangent u w hw⟫ ^ 2 := by rw [← Finset.mul_sum, sum, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

private lemma transverse (hn : 2 ≤ n) (u v : Directions n) :
    ∃ w : Directions n, ⟪u.val, w.val⟫ = 0 ∧ ⟪v.val, w.val⟫ = 0 := by
  let L : Ambient n →ₗ[ℝ] (ℝ × ℝ) :=
    (innerₛₗ ℝ u.val).prod (innerₛₗ ℝ v.val)
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp [Ambient, Module.finrank_prod] at this
    omega
  obtain ⟨z, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have h₁ : ⟪u.val, z⟫ = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hz)
  have h₂ : ⟪v.val, z⟫ = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hz)
  refine ⟨⟨‖z‖⁻¹ • z, by simp [norm_smul, hne]⟩, ?_, ?_⟩ <;>
    simp [real_inner_smul_right, h₁, h₂]

private lemma polar_integral {F : ℝ → ℝ → ℝ} {a : ℝ}
    (hc : Continuous F.uncurry) (hb : ∀ t, (∫ θ in (0 : ℝ)..π, F θ t) ≤ a) :
    (∫ θ in (0 : ℝ)..π, ∫ t in (0 : ℝ)..π, sin t * F θ t) ≤ 2 * a := by
  let G := fun θ t => sin t * F θ t
  have hG : Continuous G.uncurry := (continuous_sin.comp continuous_snd).mul hc
  let μ := (volume : Measure ℝ).restrict (Ioc 0 π)
  have hi : Integrable G.uncurry (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict]
    exact (hG.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := π)).prod (isCompact_Icc (a := 0) (b := π)))).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp_rw [intervalIntegral.integral_of_le pi_pos.le]
  rw [integral_integral_swap hi]
  have hs : IntegrableOn (fun t => sin t * a) (Ioc 0 π) := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mp
      ((continuous_sin.mul continuous_const).intervalIntegrable _ _)
  have he : (∫ t in Ioc (0 : ℝ) π, sin t * a) = 2 * a := by
    rw [← intervalIntegral.integral_of_le pi_pos.le, intervalIntegral.integral_mul_const,
      integral_sin, cos_zero, cos_pi]
    ring
  refine le_trans (setIntegral_mono_on hi.integral_prod_right hs measurableSet_Ioc ?_) he.le
  intro t ht
  change (∫ θ in Ioc (0 : ℝ) π, sin t * F θ t) ≤ _
  rw [integral_const_mul, ← intervalIntegral.integral_of_le pi_pos.le]
  exact mul_le_mul_of_nonneg_left (hb t) (sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2)

private lemma sine_integral {g d F : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (d t) t) (hd : ∀ t, HasDerivAt d (F t - g t) t)
    (hc : Continuous F) :
    (∫ t in (0 : ℝ)..π, sin t * F t) = g 0 + g π := by
  have h (t : ℝ) : HasDerivAt (fun x => sin x * d x - cos x * g x) (sin t * F t) t :=
    (((hasDerivAt_sin t).mul (hd t)).sub ((hasDerivAt_cos t).mul (hg t))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    ((continuous_sin.mul hc).intervalIntegrable _ _)]
  simp [add_comm]

private lemma meridian_lower (hs : B.Strict) (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) :
    2 * B.s v.val ≤ ∫ θ in (0 : ℝ)..π, B.s (circle u v ho θ).val := by
  have H := Approximation.isSupport_of_radius
    (fun x => (B.smooth x).differentiableAt (by simp)) B.positive (by
      intro x y h
      obtain ⟨r, hr, h'⟩ := B.strict_hessian hs x y h
      exact ⟨r, hr.le, h'⟩)
  obtain ⟨z, hz, he⟩ := (H v).1
  have hc : Continuous (fun θ => B.s (circle u v ho θ).val) := by
    refine continuous_iff_continuousAt.mpr fun θ => (B.smooth _).continuousAt.comp
      (f := fun a => (circle u v ho a).val) ?_
    unfold circle
    fun_prop
  have ha : IntervalIntegrable (fun θ => cos θ * ⟪z, u.val⟫) volume 0 π := (continuous_cos.mul (continuous_const (y := ⟪z, u.val⟫))).intervalIntegrable
    (μ := volume) 0 π
  have hb : IntervalIntegrable (fun θ => sin θ * B.s v.val) volume 0 π := (continuous_sin.mul (continuous_const (y := B.s v.val))).intervalIntegrable
    (μ := volume) 0 π
  refine le_trans (b := ∫ θ in (0 : ℝ)..π, cos θ * ⟪z, u.val⟫ + sin θ * B.s v.val)
    ?_ (intervalIntegral.integral_mono_on pi_pos.le (ha.add hb) (hc.intervalIntegrable _ _) ?_)
  · rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, integral_cos, integral_sin,
      sin_zero, sin_pi, cos_zero, cos_pi]
    exact le_of_eq (by ring)
  · intro θ _
    have hi := H.inner_le hz (circle u v ho θ)
    simp only [circle, inner_add_right, real_inner_smul_right, he] at hi
    exact hi

private def vel (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) : Directions n :=
  circle u v ho (θ + π / 2)

private lemma vel_val (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) :
    (vel u v ho θ).val = -sin θ • u.val + cos θ • v.val := by
  simp [vel, circle, cos_add_pi_div_two, sin_add_pi_div_two]

private lemma vel_orthogonal (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) :
    ⟪(circle u v ho θ).val, (vel u v ho θ).val⟫ = 0 := by
  simp [vel_val, circle, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, ho, show ⟪v.val, u.val⟫ = 0 by rw [real_inner_comm, ho]]
  ring

private lemma circle_deriv (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) :
    HasDerivAt (fun x => (circle u v ho x).val) (vel u v ho θ).val θ := by
  rw [vel_val]
  exact ((hasDerivAt_cos θ).smul_const u.val).add ((hasDerivAt_sin θ).smul_const v.val)

private lemma vel_deriv (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) :
    HasDerivAt (fun x => (vel u v ho x).val) (-(circle u v ho θ).val) θ := by
  simp_rw [vel_val]
  refine (((hasDerivAt_sin θ).neg.smul_const u.val).add
    ((hasDerivAt_cos θ).smul_const v.val)).congr_deriv ?_
  simp [circle, add_comm]

private lemma continuous_data {X : Type} [TopologicalSpace X] {u : X → Directions n}
    (hu : Continuous fun x => (u x).val) :
    Continuous (fun x => B.s (u x).val) ∧ Continuous (fun x => fderiv ℝ B.s (u x).val) ∧
    Continuous (fun x => fderiv ℝ (fderiv ℝ B.s) (u x).val) := by
  have hd x := (B.smooth (u x)).fderiv_right (m := ∞) (by simp)
  exact ⟨continuous_iff_continuousAt.mpr fun x =>
      (B.smooth (u x)).continuousAt.comp (f := fun a => (u a).val) hu.continuousAt,
    continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt.comp (f := fun a => (u a).val) hu.continuousAt,
    continuous_iff_continuousAt.mpr fun x =>
      ((hd x).fderiv_right (m := ∞) (by simp)).continuousAt.comp (f := fun a => (u a).val) hu.continuousAt⟩

private lemma continuous_R {X : Type} [TopologicalSpace X] {u : X → Directions n}
    {v : X → Ambient n} (hu : Continuous fun x => (u x).val) (hv : Continuous v) :
    Continuous (fun x => radius B.s (u x) (v x)) := by
  obtain ⟨hg, hd, he⟩ := continuous_data B hu
  exact (((he.clm_apply hv).clm_apply hv).sub (hd.clm_apply hu)).add hg

private def proj (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) : ℝ :=
  cos θ * B.s (circle u v ho θ).val -
    sin θ * fderiv ℝ B.s (circle u v ho θ).val (vel u v ho θ).val

private lemma proj_deriv (u v : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) :
    HasDerivAt (proj B u v ho) (-sin θ * radius B.s (circle u v ho θ) (vel u v ho θ).val) θ := by
  have hg := B.smooth (circle u v ho θ)
  have hc := circle_deriv u v ho θ
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ hc
  have he := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt θ hc
  refine (((hasDerivAt_cos θ).mul hd).sub
    ((hasDerivAt_sin θ).mul (he.clm_apply (vel_deriv u v ho θ)))).congr_deriv ?_
  simp only [radius, map_neg, Function.comp_apply]
  ring

private def integrand (u v w : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) : ℝ :=
  sin θ ^ 2 * radius B.s (circle u v ho θ) w.val + cos θ * proj B u v ho θ

private lemma integrand_cont {X : Type} [TopologicalSpace X] (u : Directions n)
    (v w : X → Directions n) (ho : ∀ x, ⟪u.val, (v x).val⟫ = 0)
    (hv : Continuous fun x => (v x).val) (hw : Continuous fun x => (w x).val)
    {θ : X → ℝ} (hθ : Continuous θ) :
    Continuous (fun x => integrand B u (v x) (w x) (ho x) (θ x)) := by
  have hc : Continuous (fun x => (circle u (v x) (ho x) (θ x)).val) :=
    ((continuous_cos.comp hθ).smul continuous_const).add ((continuous_sin.comp hθ).smul hv)
  have hd : Continuous (fun x => (vel u (v x) (ho x) (θ x)).val) := by
    simp_rw [vel_val]
    exact ((continuous_sin.comp hθ).neg.smul continuous_const).add
      ((continuous_cos.comp hθ).smul hv)
  obtain ⟨hg, hL, _⟩ := continuous_data B hc
  exact (((continuous_sin.comp hθ).pow 2).mul (continuous_R B hc hw)).add
    ((continuous_cos.comp hθ).mul (((continuous_cos.comp hθ).mul hg).sub
      ((continuous_sin.comp hθ).mul (hL.clm_apply hd))))

private lemma meridian_upper (hs : B.Strict) (hε : 0 < ε)
    (hp : ∀ u i, ε * (∑ j, (B.radii u j)⁻¹) ≤ (B.radii u i)⁻¹)
    (u v w : Directions n) (ho : ⟪u.val, v.val⟫ = 0)
    (hw : ⟪u.val, w.val⟫ = 0) (hw' : ⟪v.val, w.val⟫ = 0) :
    (∫ θ in (0 : ℝ)..π, integrand B u v w ho θ) ≤
      (1 + ε⁻¹) * Support.width (fun x => B.s x.val) u := by
  let c := circle u v ho
  let d := vel u v ho
  let P := proj B u v ho
  let R := fun θ => radius B.s (c θ) (d θ).val
  let D := fun θ => cos θ * P θ + (1 + ε⁻¹ - sin θ) * (sin θ * R θ)
  have hD (θ : ℝ) : HasDerivAt (fun x => (sin x - (1 + ε⁻¹)) * P x) (D θ) θ := by
    refine (((hasDerivAt_sin θ).sub_const (1 + ε⁻¹)).mul (proj_deriv B u v ho θ)).congr_deriv ?_
    unfold D P R c d
    ring
  have hc : Continuous (fun x => (c x).val) :=
    continuous_iff_continuousAt.mpr fun x => (circle_deriv u v ho x).continuousAt
  have hd : Continuous (fun x => (d x).val) :=
    continuous_iff_continuousAt.mpr fun x => (vel_deriv u v ho x).continuousAt
  have hP : Continuous P :=
    continuous_iff_continuousAt.mpr fun x => (proj_deriv B u v ho x).continuousAt
  have hDc : Continuous D := (continuous_cos.mul hP).add
    ((continuous_const.sub continuous_sin).mul (continuous_sin.mul (continuous_R B hc hd)))
  have hi : Continuous (integrand B u v w ho) :=
    integrand_cont B u (fun _ => v) (fun _ => w) (fun _ => ho) continuous_const
      continuous_const continuous_id'
  refine le_trans (intervalIntegral.integral_mono_on pi_pos.le (hi.intervalIntegrable _ _)
    (hDc.intervalIntegrable _ _) ?_) ?_
  · intro θ hθ
    have hV : ⟪(c θ).val, (d θ).val⟫ = 0 := vel_orthogonal u v ho θ
    have hW : ⟪(c θ).val, w.val⟫ = 0 := by
      simp [c, circle, inner_add_left, real_inner_smul_left, hw, hw']
    obtain ⟨r, hr, h⟩ := B.strict_hessian hs (c θ) (d θ) hV
    have hR : 0 ≤ R θ := hr.le.trans (radius_unique (hasRadius_ambient _ _ hV (B.smooth _)) h).ge
    have hT := radius_pinching B hs hε hp (c θ) w (d θ) hW hV
    have hTR : radius B.s (c θ) w.val ≤ ε⁻¹ * R θ := by
      rw [le_inv_mul_iff₀ hε]
      exact hT
    have hS := sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have hL : sin θ ≤ 1 := sin_le_one θ
    change sin θ ^ 2 * radius B.s (c θ) w.val + cos θ * P θ ≤ D θ
    unfold D
    rw [add_comm]
    refine add_le_add_right ((mul_le_mul_of_nonneg_left hTR (sq_nonneg _)).trans ?_) _
    calc
      _ = (sin θ * ε⁻¹) * (sin θ * R θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_right hL (inv_pos.mpr hε).le]) (mul_nonneg hS hR)
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ)
      (hDc.intervalIntegrable _ _)]
    simp [P, proj, circle, Support.width]
    exact le_of_eq (by ring)

private lemma integrand_eq (u v w : Directions n) (ho : ⟪u.val, v.val⟫ = 0) (θ : ℝ) :
    let x := (circle u v ho θ).val
    integrand B u v w ho θ - B.s x =
      fderiv ℝ (fderiv ℝ B.s) x (sin θ • w.val) (sin θ • w.val) +
        fderiv ℝ B.s x (sin θ • -v.val) := by
  let L := fderiv ℝ B.s (circle u v ho θ).val
  have h : sin θ * L (circle u v ho θ).val + cos θ * L (vel u v ho θ).val = L v.val := by
    rw [vel_val]
    simp only [circle, map_add, map_smul, smul_eq_mul]
    linear_combination L v.val * sin_sq_add_cos_sq θ
  dsimp only [integrand, radius, proj]
  have hmul (a : ℝ) (D : Ambient n →L[ℝ] ℝ) (v : Ambient n) : (a • D) v = a * D v := rfl
  simp only [map_smul, hmul, smul_eq_mul, map_neg]
  linear_combination B.s (circle u v ho θ).val * sin_sq_add_cos_sq θ - sin θ * h

set_option maxHeartbeats 600000 in
private lemma longitude_integral (u v w : Directions n) (ho : ⟪v.val, w.val⟫ = 0)
    (hu : ∀ t, ⟪u.val, (circle v w ho t).val⟫ = 0) (θ : ℝ) :
    (∫ t in (0 : ℝ)..π, sin t *
      integrand B u (circle v w ho t) (vel v w ho t) (hu t) θ) =
    B.s (circle u (circle v w ho 0) (hu 0) θ).val +
    B.s (circle u (circle v w ho π) (hu π) θ).val := by
  let c := fun t => circle u (circle v w ho t) (hu t) θ
  let d := fun t => sin θ • (vel v w ho t).val
  have hc t : HasDerivAt (fun x => (c x).val) (d t) t :=
    ((circle_deriv v w ho t).const_smul (sin θ)).const_add (cos θ • u.val)
  have hd t : HasDerivAt d (sin θ • -(circle v w ho t).val) t :=
    (vel_deriv v w ho t).const_smul (sin θ)
  refine sine_integral (g := fun t => B.s (c t).val)
    (d := fun t => fderiv ℝ B.s (c t).val (d t)) ?_ ?_ ?_
  · intro t
    exact ((B.smooth _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hc t)
  · intro t
    have hg := ((B.smooth (c t)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have he := (hg.hasFDerivAt.comp_hasDerivAt t (hc t)).clm_apply (hd t)
    exact he.congr_deriv (integrand_eq B u (circle v w ho t) (vel v w ho t) (hu t) θ).symm
  · exact integrand_cont B u (circle v w ho) (vel v w ho) hu
      (continuous_iff_continuousAt.mpr fun t => (circle_deriv v w ho t).continuousAt)
      (continuous_iff_continuousAt.mpr fun t => (vel_deriv v w ho t).continuousAt)
      continuous_const

/-- The polar integral estimate compares widths in perpendicular directions. -/
theorem width_comparison_orthogonal (hn : 2 ≤ n) (hs : B.Strict) (hε : 0 < ε)
    (hp : ∀ u i, ε * (∑ j, (B.radii u j)⁻¹) ≤ (B.radii u i)⁻¹)
    (u v : Directions n) (huv : ⟪u.val, v.val⟫ = 0) :
    Support.width (fun x => B.s x.val) v ≤
      (1 + ε⁻¹) * Support.width (fun x => B.s x.val) u := by
  obtain ⟨w, huw, hvw⟩ := transverse hn u v
  let e := circle v w hvw
  let z := vel v w hvw
  have he (t : ℝ) : ⟪u.val, (e t).val⟫ = 0 := by
    simp [e, circle, inner_add_right, real_inner_smul_right, huv, huw]
  have hz (t : ℝ) : ⟪u.val, (z t).val⟫ = 0 := he (t + π / 2)
  let F := fun θ t => integrand B u (e t) (z t) (he t) θ
  have hc : Continuous F.uncurry := by
    have hc₁ : Continuous (fun t => (e t).val) :=
      continuous_iff_continuousAt.mpr fun t => (circle_deriv v w hvw t).continuousAt
    have hc₂ : Continuous (fun t => (z t).val) :=
      continuous_iff_continuousAt.mpr fun t => (vel_deriv v w hvw t).continuousAt
    exact integrand_cont B u (e ∘ Prod.snd) (z ∘ Prod.snd) (fun p => he p.2)
      (hc₁.comp continuous_snd) (hc₂.comp continuous_snd) continuous_fst
  have hi := polar_integral hc fun t =>
    meridian_upper B hs hε hp u (e t) (z t) (he t) (hz t) (vel_orthogonal v w hvw t)
  let g := fun t θ => B.s (circle u (e t) (he t) θ).val
  have hθ (θ : ℝ) : (∫ t in (0 : ℝ)..π, sin t * F θ t) = g 0 θ + g π θ :=
    longitude_integral B u v w hvw he θ
  have hg (t : ℝ) : IntervalIntegrable (g t) volume 0 π := by
    have hc' : Continuous (fun θ => (circle u (e t) (he t) θ).val) :=
      continuous_iff_continuousAt.mpr fun θ => (circle_deriv u (e t) (he t) θ).continuousAt
    exact (continuous_data B hc').1.intervalIntegrable _ _
  simp_rw [hθ] at hi
  rw [intervalIntegral.integral_add (hg 0) (hg π)] at hi
  have hl (t : ℝ) : 2 * B.s (e t).val ≤ ∫ θ in (0 : ℝ)..π, g t θ :=
    meridian_lower B hs u (e t) (he t)
  have h := (add_le_add (hl 0) (hl π)).trans hi
  rw [← mul_add, show (e 0).val = v.val by simp [e, circle],
    show (e π).val = (-v).val by simp [e, circle]] at h
  exact le_of_mul_le_mul_left h (by norm_num)

/-- The width comparison of Lemma 4.2 for n ≥ 2. A common perpendicular
direction permits two applications of the perpendicular case. -/
theorem width_comparison (hn : 2 ≤ n) (hs : B.Strict) (hε : 0 < ε)
    (hp : ∀ u i, ε * (∑ j, (B.radii u j)⁻¹) ≤ (B.radii u i)⁻¹)
    (u v : Directions n) :
    Support.width (fun x => B.s x.val) u ≤
      (1 + ε⁻¹) ^ 2 * Support.width (fun x => B.s x.val) v := by
  obtain ⟨w, hu, hv⟩ := transverse hn u v
  rw [sq, mul_assoc]
  exact (width_comparison_orthogonal B hn hs hε hp w u (by rw [real_inner_comm, hu])).trans
    (mul_le_mul_of_nonneg_left (width_comparison_orthogonal B hn hs hε hp v w hv)
      (by positivity))

end ChristoffelMinkowski.Spherical
