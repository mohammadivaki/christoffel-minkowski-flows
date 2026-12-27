module

public import ChristoffelMinkowski.ShortPrimitive

/-!
# The nonlocal term on a short interval

Subtract the time primitive of the multiplier times the prescribed
weight and the initial local speed times t. The remainder solves a
local parabolic equation whose forcing vanishes initially.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T A B C d M R ε : ℝ} {n k : ℕ} {a : ℝ → ℝ}
    {f φ ψ : Ambient n → ℝ} {x : Ambient n}

def seed (f ψ : Ambient n → ℝ) (a : ℝ → ℝ) (t : ℝ) (x : Ambient n) :=
  t * f x + primitive a t * ψ x

theorem seed_smooth (hf : ContDiffAt ℝ 2 f x) (hψ : ContDiffAt ℝ 2 ψ x)
    (a : ℝ → ℝ) (t : ℝ) : ContDiffAt ℝ 2 (seed f ψ a t) x :=
  (contDiffAt_const.mul hf).add (contDiffAt_const.mul hψ)

theorem seed_value (hf : ContDiffAt ℝ 2 f x) (hψ : ContDiffAt ℝ 2 ψ x)
    (a : ℝ → ℝ) (t : ℝ) :
    variation (seed f ψ a t) x = t • variation f x + primitive a t • variation ψ x := by
  unfold seed
  rw [variation_add (contDiffAt_const.mul hf) (contDiffAt_const.mul hψ),
    variation_smul hf,variation_smul hψ]

theorem seed_rate (ha : Continuous a) (f ψ : Ambient n → ℝ) (t : ℝ) (x : Ambient n) :
    HasDerivAt (fun s => seed f ψ a s x) (f x + a t * ψ x) t := by
  simpa only [one_mul,seed,Pi.add_apply] using! ((hasDerivAt_id' t).mul_const (f x)).add
    ((primitive_rate ha t).mul_const (ψ x))

@[simp] theorem seed_zero (f ψ : Ambient n → ℝ) (a : ℝ → ℝ) (x : Ambient n) :
    seed f ψ a 0 x = 0 := by simp [seed]

def product : Round n α T →L[ℝ] States n α T →L[ℝ] States n α T :=
  (ContinuousLinearMap.lsmul ℝ ℝ).compHolder₂

theorem product_apply (a : Round n α T) (u : States n α T) (p) :
    product a u p = a p • u p := by
  rw [product,ContinuousLinearMap.compHolder₂_apply]
  rfl

theorem product_norm (a : Round n α T) (u : States n α T) :
    ‖product a u‖ ≤ ‖a‖ * ‖u‖ := by
  refine ((ContinuousLinearMap.lsmul ℝ ℝ).norm_compHolder₂_apply_le a u).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right ContinuousLinearMap.opNorm_lsmul_le
    (norm_nonneg a)).trans_eq (one_mul _)

theorem short_scale (A : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ T : ℝ, 0 < T → T ≤ τ → (T + √T) * A ≤ ε := by
  have hc : Continuous (fun t : ℝ => (t + √t) * A) :=
    (continuous_id.add continuous_id.sqrt).mul continuous_const
  have he : ∀ᶠ t : ℝ in 𝓝 0, (t + √t) * A < ε :=
    hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨min (r/2) 1,by positivity,min_le_right _ _,fun t ht ht' => (h ?_).le⟩
  rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
  exact (ht'.trans (min_le_left _ _)).trans_lt (half_lt_self hr)

structure Perturbation (k : ℕ) (φ f : Ambient n → ℝ) (hT : 0 < T)
    (Z : States n α T) (R ε : ℝ) (b : States n α T → States n α T) : Prop where
  small : Contraction.Small Z R ε b
  continuous : ∀ u ∈ closedBall Z R, Continuous (mu k φ hT u)
  lift : ∀ u ∈ closedBall Z R, ∀ p,
    liftPrimitive n α T (mu k φ hT u) p = primitive (mu k φ hT u) p.val.time
  value : ∀ u ∈ closedBall Z R, ∀ p,
    b u p = p.val.time • variation f p.val.space.val +
      primitive (mu k φ hT u) p.val.time • variation (prescribed k φ) p.val.space.val

theorem short_perturbation (hφ : WeakLimit.StrictData (area n) k φ)
    (hd : 0 < d) (M : ℝ) (hC : 0 < C) (hα : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ ∀ T : ℝ, ∀ hT : 0 < T, T ≤ τ →
      ∀ f : Ambient n → ℝ, ThreeBounds C f → ∀ (Z : States n α T) (R : ℝ),
      (∀ u ∈ closedBall Z R, inside k d M u) →
      ∃ b, Perturbation k φ f hT Z R ε b := by
  obtain ⟨B,hB,h⟩ := coefficient_bounds hφ hd M
  obtain ⟨D,hD,hψ⟩ := static_smooth hα hα₁ (variation_smooth (prescribed_smooth hφ))
  obtain ⟨A,hA,hf⟩ := variation_bounds n hC hα hα₁
  obtain ⟨τ,hτ,hτ₁,he⟩ := short_scale (A + B*D) hε
  refine ⟨τ,hτ,hτ₁,?_⟩
  intro T hT ht f hF Z R hz
  have hT₁ := ht.trans hτ₁
  obtain ⟨V,hV,hv⟩ := time_field n hα hα₁ hT hT₁
  obtain ⟨F,hF',hf'⟩ := hf T f hF
  obtain ⟨G,hG,hg⟩ := hψ T
  let I := fun u : States n α T => liftPrimitive n α T (mu k φ hT u)
  have hc (u) (hu : u ∈ closedBall Z R) := h.mu_cont hα hT (hz _ hu)
  have hb (u) (hu : u ∈ closedBall Z R) := h.mu_bound hT (hz _ hu)
  have hl (u) (hu : u ∈ closedBall Z R) :=
    liftPrimitive_spec n hα hα₁ hT hT₁ (hc u hu) hB.le (hb u hu)
  refine ⟨fun u => product V F + product (I u) G,⟨?_,?_⟩,hc,fun u hu => (hl u hu).1,?_⟩
  · intro u hu
    refine (norm_add_le _ _).trans ((add_le_add (product_norm V F)
      (product_norm (I u) G)).trans ?_)
    refine (add_le_add (mul_le_mul hv hf' (norm_nonneg _) (by positivity))
      (mul_le_mul (hl u hu).2 hg (norm_nonneg _) (by positivity))).trans ?_
    rw [mul_assoc,← mul_add]
    exact he T hT ht
  · intro u hu v hv'
    have hil : ‖I u - I v‖ ≤ (T + √T) * (B * ‖u - v‖) :=
      liftPrimitive_diff n hα hα₁ hT hT₁ (hc u hu) (hc v hv') hB.le (hb u hu) (hb v hv')
        (by positivity) (h.mu_lip hT (hz _ hu) (hz _ hv'))
    rw [add_sub_add_left_eq_sub,← sub_apply,← map_sub]
    refine (product_norm _ _).trans ((mul_le_mul hil hg (norm_nonneg _) (by positivity)).trans ?_)
    rw [← mul_assoc,mul_right_comm (a := (T+√T)*B),mul_assoc (T+√T)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA.le)
      (by positivity)).trans (he T hT ht)
  · intro u hu p
    rw [HolderSpace.add_apply,product_apply,product_apply,hV,hF',hG]
    exact congrArg (fun r : ℝ => p.val.time • variation f p.val.space.val +
      r • variation (prescribed k φ) p.val.space.val) ((hl u hu).1 p)

end ChristoffelMinkowski.Short

