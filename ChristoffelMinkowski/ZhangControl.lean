module

public import ChristoffelMinkowski.ZhangSmooth

/-!
# Hölder norms and linear operations
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

namespace Control

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {B : ℝ}
    {x y : Directions n → E} {z : Directions n → F}

theorem nonneg (h : Control α C x) : 0 ≤ C := by
  obtain ⟨u⟩ := directions_nonempty n
  exact (norm_nonneg _).trans (h.bound u)

theorem mono (h : Control α B x) (hBC : B ≤ C) : Control α C x :=
  ⟨fun u => (h.bound u).trans hBC,fun u v =>
    (h.holder u v).trans (mul_le_mul_of_nonneg_right hBC (Real.rpow_nonneg (norm_nonneg _) _))⟩

theorem zero (α : ℝ) (n : ℕ) (E : Type*) [NormedAddCommGroup E] :
    Control α 0 (0 : Directions n → E) := by
  constructor <;> intros <;> simp

theorem add (hx : Control α B x) (hy : Control α C y) : Control α (B+C) (x+y) := by
  refine ⟨fun u => (norm_add_le _ _).trans (add_le_add (hx.bound u) (hy.bound u)),?_⟩
  intro u v
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hx.holder u v) (hy.holder u v))

theorem neg (hx : Control α B x) : Control α B (-x) := by
  refine ⟨fun u => by simpa only [Pi.neg_apply,norm_neg] using hx.bound u,?_⟩
  intro u v
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev]
  exact hx.holder u v

theorem sub (hx : Control α B x) (hy : Control α C y) : Control α (B+C) (x-y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

theorem smul [NormedSpace ℝ E] (hx : Control α B x) (a : ℝ) :
    Control α (‖a‖ * B) (a • x) := by
  constructor
  · intro u
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hx.bound u) (norm_nonneg _)
  intro u v
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hx.holder u v) (norm_nonneg _)

theorem prod (hx : Control α B x) (hz : Control α C z) :
    Control α (max B C) (fun u => (x u,z u)) := by
  refine ⟨fun u => max_le_max (hx.bound u) (hz.bound u),?_⟩
  intro u v
  exact max_le ((hx.mono (le_max_left B C)).holder u v) ((hz.mono (le_max_right B C)).holder u v)

theorem compLinear [NormedSpace ℝ E] [NormedSpace ℝ F] (hx : Control α B x) (T : E →L[ℝ] F) :
    Control α (‖T‖ * B) (T ∘ x) := by
  refine ⟨fun u => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx.bound u) (norm_nonneg _)),?_⟩
  intro u v
  rw [Function.comp_apply,Function.comp_apply,← map_sub,mul_assoc]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx.holder u v) (norm_nonneg _))

theorem apply [NormedSpace ℝ E] [NormedSpace ℝ F] {T : Directions n → E →L[ℝ] F}
    (hT : Control α C T) (hx : Control α B x) :
    Control α (2 * C * B) (fun u => T u (x u)) := by
  have hc := hT.nonneg
  have hb := hx.nonneg
  constructor
  · intro u
    refine ((T u).le_opNorm _).trans ((mul_le_mul (hT.bound u) (hx.bound u)
      (norm_nonneg _) hc).trans ?_)
    nlinarith
  intro u v
  have ht := norm_sub_le_norm_sub_add_norm_sub (T u (x u)) (T u (x v)) (T v (x v))
  rw [← map_sub] at ht
  change _ ≤ ‖T u (x u - x v)‖ + ‖(T u - T v) (x v)‖ at ht
  apply ht.trans
  rw [show 2*C*B*‖u.val-v.val‖^α =
    C*(B*‖u.val-v.val‖^α) + (C*‖u.val-v.val‖^α)*B by ring]
  exact add_le_add (((T u).le_opNorm _).trans
    (mul_le_mul (hT.bound u) (hx.holder u v) (norm_nonneg _) hc))
    (((T u - T v).le_opNorm _).trans (mul_le_mul (hT.holder u v) (hx.bound v)
      (norm_nonneg _) (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg _) _))))

end Control

end ChristoffelMinkowski.Zhang
