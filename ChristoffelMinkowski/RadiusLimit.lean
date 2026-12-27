module

public import ChristoffelMinkowski.SupportData

/-!
# Convergence of the support Hessians in Section 7

The acceleration at time zero of a unit speed great circle starting at u is −u.
Thus the spherical Hessian on a unit tangent vector w is the ambient Hessian
on w minus the radial derivative at u. At each base point, convergence of
the first two derivatives and the values implies uniform convergence of the
support Hessians in all unit tangent directions.
-/

public section
noncomputable section

open Set Filter Metric Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.WeakLimit

open Homotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On unit tangent vectors, the support Hessian of the restriction of g to the sphere. -/
@[expose] def radius (g : E → ℝ) (u : Sphere E) (w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ g) u.val w w - fderiv ℝ g u.val u.val + g u.val

theorem hasRadius_ambient {g : E → ℝ} (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0)
    (hg : ContDiffAt ℝ ∞ g u.val) :
    HasRadius u v ho (fun x => g x.val) (radius g u v.val) := by
  let c := fun t => (circle u v ho t).val
  let d := fun t => -Real.sin t • u.val + Real.cos t • v.val
  have hc : ∀ t, HasDerivAt c (d t) t := fun t =>
    ((Real.hasDerivAt_cos t).smul_const u.val).add ((Real.hasDerivAt_sin t).smul_const v.val)
  have hc₀ : c 0 = u.val := by simp [c, circle]
  have hd₀ : d 0 = v.val := by simp [d]
  have hd : HasDerivAt d (-u.val) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const v.val))
  refine ⟨fun t => fderiv ℝ g (c t) (d t), ?_, ?_⟩
  · have ht : Tendsto c (𝓝 0) (𝓝 u.val) := hc₀ ▸ (hc 0).continuousAt
    filter_upwards [ht.eventually ((hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
      (by simp))] with t h
    exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hc t)
  · have hD : DifferentiableAt ℝ (fderiv ℝ g) (c 0) := by
      rw [hc₀]
      exact (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    refine ((hD.hasFDerivAt.comp_hasDerivAt 0 (hc 0)).clm_apply hd).congr_deriv ?_
    simp only [Function.comp_apply, hc₀, hd₀, radius, map_neg, sub_eq_add_neg]
    ring

theorem continuous_radius (g : E → ℝ) (u : Sphere E) : Continuous (radius g u) :=
  (((continuous_const.clm_apply continuous_id).clm_apply continuous_id).sub
    continuous_const).add continuous_const

private lemma tendsto_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → E → V} {g : E → V} {x : E} (m : ℕ)
    (h : Tendsto (fun j => iteratedFDeriv ℝ (m + 1) (f j) x) atTop
      (𝓝 (iteratedFDeriv ℝ (m + 1) g x))) :
    Tendsto (fun j => iteratedFDeriv ℝ m (fderiv ℝ (f j)) x) atTop
      (𝓝 (iteratedFDeriv ℝ m (fderiv ℝ g) x)) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] at h
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryRightEquiv' ℝ m E V).continuous.tendsto _).comp h

private lemma tendsto_first {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℕ → E → V} {g : E → V} {x : E}
    (h : Tendsto (fun j => iteratedFDeriv ℝ 1 (f j) x) atTop
      (𝓝 (iteratedFDeriv ℝ 1 g x))) :
    Tendsto (fun j => fderiv ℝ (f j) x) atTop (𝓝 (fderiv ℝ g x)) := by
  have H := tendsto_derivatives (f := f) (g := g) (x := x) 0 h
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] V)).continuous.tendsto _).comp H

theorem SmoothLimit.radius_uniform [FiniteDimensional ℝ E]
    {f : ℕ → E → ℝ} {g : E → ℝ} (h : SmoothLimit f g) (u : Sphere E) :
    TendstoUniformlyOn (fun j => radius (f j) u) (radius g u) atTop (sphere (0 : E) 1) := by
  let D := fun (q : E → ℝ) =>
    (fderiv ℝ (fderiv ℝ q) u.val, fderiv ℝ q u.val, q u.val)
  let F := fun (p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) × ℝ) (w : E) =>
    p.1 w w - p.2.1 u.val + p.2.2
  have hc : Continuous F.uncurry :=
    (((continuous_fst.fst.clm_apply continuous_snd).clm_apply continuous_snd).sub
      (continuous_fst.snd.fst.clm_apply continuous_const)).add continuous_fst.snd.snd
  have h₁ := tendsto_first (f := f) (g := g) (x := u.val) ((h 1).tendsto_at u.prop)
  have h₂ := tendsto_derivatives (f := f) (g := g) (x := u.val) 1 ((h 2).tendsto_at u.prop)
  have h₃ := tendsto_first (f := fun j => fderiv ℝ (f j)) (g := fderiv ℝ g) (x := u.val) h₂
  have ht : Tendsto (fun j => D (f j)) atTop (𝓝 (D g)) :=
    h₃.prodMk_nhds (h₁.prodMk_nhds (h.pointwise u))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨U, hU, hdist⟩ := (isCompact_sphere (0 : E) 1).mem_uniformity_of_prod
    (f := F) hc.continuousOn (mem_univ (D g)) (Metric.dist_mem_uniformity hε)
  rw [nhdsWithin_univ] at hU
  filter_upwards [ht.eventually hU] with j hj
  intro w hw
  rw [dist_comm]
  exact hdist _ hj w hw

end ChristoffelMinkowski.WeakLimit
