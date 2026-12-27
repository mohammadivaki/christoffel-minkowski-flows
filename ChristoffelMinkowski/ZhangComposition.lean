module

public import ChristoffelMinkowski.ZhangForm

/-!
# Hölder estimates for smooth composition
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {R B : ℝ} {x y : Directions n → E}

theorem Control.smooth [FiniteDimensional ℝ E] (α R : ℝ) (n : ℕ)
    {G : E → F} (hG : ContDiff ℝ ∞ G) :
    ∃ L > (0 : ℝ), ∀ z : Directions n → E, Control α R z → Control α L (G ∘ z) := by
  obtain ⟨K,hK⟩ := compact_lip (F' := G) (isCompact_closedBall (0:E) R)
    (fun _ _ => hG.contDiffAt.of_le (by simp))
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn
    hG.continuous.continuousOn
  refine ⟨max 1 (max A (K*R)),lt_of_lt_of_le one_pos (le_max_left _ _),fun z hz => ?_⟩
  have hb (u) : z u ∈ closedBall (0:E) R := mem_closedBall_zero_iff.mpr (hz.bound u)
  refine ⟨fun u => (hA _ (hb u)).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro u v
  refine (hK.norm_sub_le (hb u) (hb v)).trans
    ((mul_le_mul_of_nonneg_left (hz.holder u v) K.coe_nonneg).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem line_norm {q d : ℝ → F} (hd : ∀ t, HasDerivAt q (d t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖d t‖ ≤ C) : ‖q 1 - q 0‖ ≤ C := by
  simpa only [sub_zero,norm_one,mul_one] using
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)

/-- The mean value estimate applied to the values and to their differences. -/
theorem Control.line {q d : ℝ → Directions n → F}
    (hd : ∀ t u, HasDerivAt (fun s => q s u) (d t u) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, Control α C (d t)) :
    Control α C (q 1 - q 0) := by
  refine ⟨fun u => line_norm (fun t => hd t u) (fun t ht => (hb t ht).bound u),?_⟩
  intro u v
  rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
  exact line_norm (fun t => (hd t u).sub (hd t v)) (fun t ht => (hb t ht).holder u v)

theorem Control.segment (hx : Control α R x) (hy : Control α R y)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Control α (3*R) (y + t • (x-y)) := by
  refine (hy.add ((hx.sub hy).smul t)).mono ?_
  rw [Real.norm_of_nonneg ht.1]
  linarith [mul_le_mul_of_nonneg_right ht.2 (add_nonneg hx.nonneg hx.nonneg)]

theorem Control.smooth_sub [FiniteDimensional ℝ E] (α R : ℝ) (n : ℕ)
    {G : E → F} (hG : ContDiff ℝ ∞ G) :
    ∃ L > (0 : ℝ), ∀ {x y : Directions n → E} {δ : ℝ},
      Control α R x → Control α R y → Control α δ (x-y) →
        Control α (L*δ) ((G ∘ x) - (G ∘ y)) := by
  obtain ⟨K,hK,h⟩ := Control.smooth α (3*R) n (hG.fderiv_right (m := ∞) (by simp))
  refine ⟨2*K,by positivity,?_⟩
  intro x y δ hx hy hd
  let z (t : ℝ) := y + t • (x-y)
  let d (t : ℝ) (u) := fderiv ℝ G (z t u) ((x-y) u)
  have hc : Control α (2*K*δ) ((G ∘ z 1) - (G ∘ z 0)) := by
    refine Control.line (d := d) (q := fun s => G ∘ z s) ?_ ?_
    · intro t u
      exact ((hG.differentiable (by simp)) (z t u)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id' t).smul_const ((x-y) u)).const_add (y u) |>.congr_deriv (one_smul ℝ _))
    · intro t ht
      exact (h (z t) (hx.segment hy ht)).apply hd
  simpa only [z,one_smul,zero_smul,add_zero,add_sub_cancel] using hc

end ChristoffelMinkowski.Zhang
