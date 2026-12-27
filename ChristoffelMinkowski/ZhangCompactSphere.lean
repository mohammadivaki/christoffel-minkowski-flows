module

public import ChristoffelMinkowski.ZhangForm
public import ChristoffelMinkowski.ZhangSchauderExtension
public import ChristoffelMinkowski.Compactness

/-!
# Compactness of the first and second derivatives on the sphere

The Hessian bounds in the annulus control the oscillation of the gradient
between nearby directions. The Hölder estimate supplies equicontinuity
of the Hessians. Arzelà–Ascoli applied to the pair selects one subsequence
along which both derivatives converge uniformly. Euler's identity then
determines the limit of the values.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology BoundedContinuousFunction
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang.Compact

open Spherical Continuation

variable {n : ℕ} {α C : ℝ} {f : Ambient n → ℝ} {fs : ℕ → Ambient n → ℝ}

abbrev Differential (n : ℕ) := Ambient n →L[ℝ] ℝ

def pair (f : Ambient n → ℝ) (u : Directions n) : Differential n × Form n :=
  (fderiv ℝ f u.val, fderiv ℝ (fderiv ℝ f) u.val)

/-- The Hessian of a homogeneous function has degree −1. -/
theorem hessian_ray (hf : Regular f) {x : Ambient n} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ f) x = ‖x‖⁻¹ • fderiv ℝ (fderiv ℝ f) (directionOf x).val := by
  have h := hf.fderiv₂_smul (dir_ne (directionOf x)) (norm_pos_iff.mpr hx)
  rwa [norm_smul_directionOf] at h

theorem gradient_ray (hf : Regular f) {x : Ambient n} (hx : x ≠ 0) :
    fderiv ℝ f x = fderiv ℝ f (directionOf x).val := by
  have h := hf.fderiv_smul (dir_ne (directionOf x)) (norm_pos_iff.mpr hx)
  rwa [norm_smul_directionOf] at h

theorem real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) (x : E) :
    ‖a • x‖ = ‖a‖ * ‖x‖ := norm_smul _ _

private theorem finite_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℝ) : IsCompact (closedBall (0 : E) r) := by
  have := FiniteDimensional.proper ℝ E
  exact isCompact_closedBall _ _

theorem second_ball (hf : Bound α C f) {u : Directions n} {x : Ambient n}
    (hx : x ∈ ball u.val (1/2 : ℝ)) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 * (‖recover n‖ * C) := by
  have ht := Schauder.mem_tube hx
  rw [hessian_ray hf.toRegular (tube_ne ht),real_smul (E := Form n),Real.norm_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _))]
  exact mul_le_mul (Schauder.inv_norm ht) (hf.second.bound _) (norm_nonneg (fderiv ℝ (fderiv ℝ f) (directionOf x).val)) zero_le_two

theorem gradient_close (hf : Bound α C f) (u v : Directions n)
    (huv : ‖u.val - v.val‖ < 1/2) :
    ‖fderiv ℝ f u.val - fderiv ℝ f v.val‖ ≤ 2 * (‖recover n‖ * C) * ‖u.val - v.val‖ := by
  have hu : u.val ∈ ball v.val (1/2 : ℝ) := by rwa [mem_ball,dist_eq_norm]
  have hd (x) (hx : x ∈ ball v.val (1/2 : ℝ)) : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.c2 x (tube_ne (Schauder.mem_tube hx))).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  exact (convex_ball v.val (1/2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le
    hd (fun _ hx => second_ball hf hx) (mem_ball_self (by norm_num)) hu

theorem equicontinuous (hα : 0 < α) (hb : ∀ i, Bound α C (fs i)) :
    Equicontinuous (fun i => pair (fs i)) := by
  intro u
  apply (Metric.equicontinuousAt_iff_right (α := Differential n × Form n)).mpr
  intro ε hε
  let d := fun v : Directions n => ‖u.val - v.val‖
  let L := ‖recover n‖ * C
  have hc : Continuous d := (continuous_const.sub continuous_subtypeVal).norm
  have h₀ : d u = 0 := by simp [d]
  have h₁ : ∀ᶠ v in 𝓝 u, d v < 1/2 :=
    (hc.tendsto u).eventually_lt_const (by rw [h₀]; norm_num)
  have h₂ : ∀ᶠ v in 𝓝 u, 2 * L * d v < ε :=
    ((continuous_const.mul hc).tendsto u).eventually_lt_const (by simpa [h₀])
  have h₃ : ∀ᶠ v in 𝓝 u, L * d v ^ α < ε :=
    ((continuous_const.mul ((Real.continuous_rpow_const hα.le).comp hc)).tendsto u).eventually_lt_const
      (by simpa [h₀,Real.zero_rpow hα.ne'])
  filter_upwards [h₁,h₂,h₃] with v hv hg hh i
  rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm (E := Form n)]
  exact max_lt ((gradient_close (hb i) u v hv).trans_lt hg) (((hb i).second.holder u v).trans_lt hh)

/-- Arzelà–Ascoli for the pair of derivatives in their operator norms. -/
theorem sphere_subseq (hα : 0 < α) (hb : ∀ i, Bound α C (fs i)) :
    ∃ (σ : ℕ → ℕ) (D : Directions n → Differential n) (H : Directions n → Form n),
      StrictMono σ ∧
      TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fs (σ i)) u.val) D atTop ∧
      TendstoUniformly (fun i (u : Directions n) => fderiv ℝ (fderiv ℝ (fs (σ i))) u.val) H atTop := by
  have he := equicontinuous hα hb
  let A (i : ℕ) : Directions n →ᵇ (Differential n × Form n) :=
    mkOfCompact ⟨pair (fs i),he.continuous i⟩
  have hc : IsCompact (closure (range A)) := by
    apply arzela_ascoli _ ((finite_ball (E := Differential n) C).prod
      (finite_ball (E := Form n) (‖recover n‖ * C)))
    · rintro _ u ⟨i,rfl⟩
      exact ⟨(mem_closedBall_zero_iff (a := (A i u).1)).mpr ((hb i).gradient u),
        (mem_closedBall_zero_iff (a := (A i u).2)).mpr ((hb i).second.bound u)⟩
    · intro u
      apply (Metric.equicontinuousAt_iff_right (α := Differential n × Form n)).mpr
      intro ε hε
      filter_upwards [(Metric.equicontinuousAt_iff_right (α := Differential n × Form n)).mp (he u) ε hε] with v hv
      rintro ⟨_,i,rfl⟩
      exact hv i
  obtain ⟨J,_,σ,hσ,hlim⟩ := hc.tendsto_subseq (x := A) (fun i => subset_closure (mem_range_self i))
  have ht : TendstoUniformly (fun i => pair (fs (σ i))) (fun u => J u) atTop := by
    apply (Metric.tendstoUniformly_iff (α := Differential n × Form n)).mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with i hi u
    exact (dist_coe_le_dist (f := J) (g := A (σ i)) u).trans_lt ((dist_comm _ _).trans_lt hi)
  refine ⟨σ,fun u => (J u).1,fun u => (J u).2,hσ,?_,?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff (α := Differential n × Form n)).mp ht ε hε] with i hi u
    exact (max_lt_iff.mp (Prod.dist_eq.symm.trans_lt (hi u))).1
  · apply (Metric.tendstoUniformly_iff (α := Form n)).mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff (α := Differential n × Form n)).mp ht ε hε] with i hi u
    exact (max_lt_iff.mp (Prod.dist_eq.symm.trans_lt (hi u))).2

end ChristoffelMinkowski.Zhang.Compact
