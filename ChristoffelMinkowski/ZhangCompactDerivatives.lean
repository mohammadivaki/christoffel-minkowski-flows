module

public import ChristoffelMinkowski.ZhangCompactSphere

/-!
# Identification of the limiting derivatives

Euler's identity reconstructs the values from the differential. We
extend the limits of the differential and Hessian along the rays with
degrees zero and −1. The Hessians then converge uniformly on every
exterior domain ‖x‖ > r with r > 0. Passing to the limit twice in the
derivative identities proves C² regularity off the origin.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang.Compact

open Spherical Continuation

variable {n : ℕ} {fs : ℕ → Ambient n → ℝ}
    {D : Directions n → Differential n} {H : Directions n → Form n}

def differential (D : Directions n → Differential n) (x : Ambient n) :=
  D (directionOf x)

def second (H : Directions n → Form n) (x : Ambient n) :=
  ‖x‖⁻¹ • H (directionOf x)

def value (D : Directions n → Differential n) (x : Ambient n) :=
  differential D x x

theorem uniform_value (hf : ∀ i, Regular (fs i))
    (hD : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs i) u.val) D atTop) :
    TendstoUniformly (fun i (u : Directions n) => fs i u.val)
      (fun u => value D u.val) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hD ε hε] with i hi u
  rw [dist_eq_norm,← (hf i).euler (dir_ne u),value,differential,direction_unit]
  have h := (D u - fderiv ℝ (fs i) u.val).le_opNorm u.val
  rw [norm_eq_of_mem_sphere,mul_one,← dist_eq_norm] at h
  exact h.trans_lt (hi u)

theorem value_limit (hf : ∀ i, Regular (fs i))
    (hD : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs i) u.val) D atTop)
    (x : Ambient n) : Tendsto (fun i => fs i x) atTop (𝓝 (value D x)) := by
  have ht := ((uniform_value hf hD).tendsto_at (directionOf x)).const_mul ‖x‖
  have he : ‖x‖ * value D (directionOf x).val = value D x := by
    rw [value,differential,direction_unit,← smul_eq_mul,← map_smul,norm_smul_directionOf]
    rfl
  rw [he] at ht
  exact ht.congr' (Eventually.of_forall fun i => by
    rw [← (hf i).hom ‖x‖ (norm_nonneg _),norm_smul_directionOf])

theorem uniform_differential (hf : ∀ i, Regular (fs i))
    (hD : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs i) u.val) D atTop) :
    TendstoUniformlyOn (fun i => fderiv ℝ (fs i)) (differential D) atTop
      {x : Ambient n | x ≠ 0} := by
  apply (hD.comp directionOf).tendstoUniformlyOn.congr
  exact Eventually.of_forall fun i _ hx => (gradient_ray (hf i) hx).symm

private theorem dist_real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x y : E) : dist (a • x) (a • y) = ‖a‖ * dist x y := dist_smul₀ _ _ _

theorem uniform_second (hf : ∀ i, Regular (fs i))
    (hH : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fderiv ℝ (fs i)) u.val)
      H atTop) {r : ℝ} (hr : 0 < r) :
    TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (fs i))) (second H) atTop
      {x : Ambient n | r < ‖x‖} := by
  apply (Metric.tendstoUniformlyOn_iff (α := Form n)).mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff (α := Form n)).mp hH (r * ε) (mul_pos hr hε)]
    with i hi x hx
  have hx' : 0 < ‖x‖ := hr.trans hx
  rw [second,hessian_ray (hf i) (norm_pos_iff.mp hx'),dist_real_smul (E := Form n),
    Real.norm_of_nonneg (inv_nonneg.mpr hx'.le),inv_mul_lt_iff₀ hx']
  exact (hi (directionOf x)).trans_le (mul_le_mul_of_nonneg_right (le_of_lt hx) hε.le)

/-- The two limits on the sphere extend to the first and second
derivatives of the homogeneous limit everywhere off the origin. -/
theorem identify (hf : ∀ i, Regular (fs i))
    (hD : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs i) u.val) D atTop)
    (hH : TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fderiv ℝ (fs i)) u.val)
      H atTop) :
    Regular (value D) ∧
      (∀ x, x ≠ 0 → fderiv ℝ (value D) x = differential D x) ∧
      ∀ x, x ≠ 0 → fderiv ℝ (fderiv ℝ (value D)) x = second H x := by
  have hv := value_limit hf hD
  have hd := uniform_differential hf hD
  have h₁ (x : Ambient n) (hx : x ≠ 0) : HasFDerivAt (value D) (differential D x) x :=
    hasFDerivAt_of_tendstoUniformlyOn (f := fs) isOpen_ne hd
      (fun i y hy => ((hf i).c2 y hy).differentiableAt two_ne_zero |>.hasFDerivAt)
      (fun y _ => hv y) hx
  have h₂ (x : Ambient n) (hx : x ≠ 0) : HasFDerivAt (differential D) (second H x) x := by
    have hg := norm_pos_iff.mpr hx
    have hr := half_pos hg
    refine hasFDerivAt_of_tendstoUniformlyOn (f := fun i => fderiv ℝ (fs i))
      (isOpen_lt continuous_const continuous_norm) (uniform_second hf hH hr)
      (fun i y hy => ?_) (fun y hy => hd.tendsto_at (norm_pos_iff.mp (hr.trans hy)))
      (half_lt_self hg)
    exact (((hf i).c2 y (norm_pos_iff.mp (hr.trans hy))).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero |>.hasFDerivAt
  refine ⟨⟨?_,?_,?_⟩,fun x hx => (h₁ x hx).fderiv,?_⟩
  · intro x
    exact tendsto_nhds_unique (hv (-x)) ((hv x).congr'
      (Eventually.of_forall fun i => ((hf i).even x).symm))
  · intro a ha x
    exact tendsto_nhds_unique (hv (a • x)) (((hv x).const_mul a).congr'
      (Eventually.of_forall fun i => ((hf i).hom a ha x).symm))
  · intro x hx
    have hg := norm_pos_iff.mpr hx
    have hr := half_pos hg
    have hc : ContDiffAt ℝ 0 (second H) x := by
      apply contDiffAt_zero.mpr
      refine ⟨{y : Ambient n | ‖x‖/2 < ‖y‖},
        (isOpen_lt continuous_const continuous_norm).mem_nhds (half_lt_self hg),
        (uniform_second hf hH hr).continuousOn (Frequently.of_forall fun i y hy => ?_)⟩
      exact ((((hf i).c2 y (norm_pos_iff.mp (hr.trans hy))).fderiv_right (m := 1)
        le_rfl).continuousAt_fderiv (by simp)).continuousWithinAt
    have hcd : ContDiffAt ℝ 1 (differential D) x :=
      (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mpr
        ⟨second H,⟨{y | y ≠ 0},eventually_ne_nhds hx,h₂⟩,hc⟩
    exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
      ⟨differential D,⟨{y | y ≠ 0},eventually_ne_nhds hx,h₁⟩,hcd⟩
  · intro x hx
    have he : fderiv ℝ (value D) =ᶠ[𝓝 x] differential D :=
      (eventually_ne_nhds hx).mono fun y hy => (h₁ y hy).fderiv
    exact he.fderiv_eq.trans (h₂ x hx).fderiv

end ChristoffelMinkowski.Zhang.Compact
