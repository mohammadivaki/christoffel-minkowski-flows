module

public import ChristoffelMinkowski.ZhangComposition

/-!
# Variation of the prescribed density in the Hölder norm
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {x y w : Ambient n → ℝ} {M R B δ : ℝ}

/-- The derivative of the density is locally Lipschitz as an operator
from the space of supports to the space of densities. -/
theorem derivative_variation (α R : ℝ) (k n : ℕ) :
    ∃ L > (0:ℝ), ∀ {x y w : Ambient n → ℝ} {δ B : ℝ},
      Bound α R x → Bound α R y → Bound α δ (x-y) → Bound α B w →
        Control α (L*δ*B) (D k x w - D k y w) := by
  let G : Mat n → Operator (Mat n) ℝ := fun A : Mat n => fderiv ℝ (elemSymmMatrix (N := n+1) k) A
  have hh : ContDiff ℝ ∞ G :=
    (Hessian.density_smooth k).fderiv_right (m := ∞) (by simp)
  obtain ⟨K,hK,h⟩ := Control.smooth_sub α R n hh
  refine ⟨2*K,by positivity,?_⟩
  intro x y w δ B hx hy hxy hw
  have hd : Control α δ ((fun u : Directions n => hessianMatrix x u.val) -
      (fun u : Directions n => hessianMatrix y u.val)) := by
    have := hxy.hessian
    simp only [hessian_sub hx.toRegular hy.toRegular] at this
    exact this
  have hb := (h hx.hessian hy.hessian hd).apply hw.hessian
  rw [← mul_assoc 2 K δ] at hb
  exact hb

theorem derivative_line (k : ℕ) (hx : Regular x) (hw : Regular w) (t : ℝ)
    (u : Directions n) :
    HasDerivAt (fun s => P k (x + s • w) u)
      (D k (x + t • w) w u) t := by
  have hm : HasDerivAt (fun s : ℝ => hessianMatrix (x + s • w) u.val)
      (hessianMatrix w u.val) t := by
    simp only [hessian_add hx (hw.smul _),hessian_smul hw]
    simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const
      (hessianMatrix w u.val)).const_add (hessianMatrix x u.val)
  exact ((Hessian.density_smooth k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hm

theorem D_zero (k : ℕ) (f : Ambient n → ℝ) : D k f 0 = 0 := by
  ext u
  have h : hessianMatrix (0 : Ambient n → ℝ) u.val = 0 := by ext; simp
  rw [D,h,map_zero]
  rfl

theorem density_remainder (α R : ℝ) (k n : ℕ) :
    ∃ L > (0:ℝ), ∀ {f x w : Ambient n → ℝ} {δ B : ℝ},
      Bound α R f → Bound α δ x → Bound α B w → δ+B ≤ 1 →
        Control α (L*(δ+B)*B) (P k (f+x+w) - P k (f+x) - D k f w) := by
  obtain ⟨L,hL,h⟩ := derivative_variation α (R+1) k n
  refine ⟨L,hL,?_⟩
  intro f x w δ B hf hx hw hb
  let Q := fun t : ℝ => P k (f+x+t • w) - t • D k f w
  let Y := fun t : ℝ => D k (f+x+t • w) w - D k f w
  have he : Control α (L*(δ+B)*B) (Q 1 - Q 0) := by
    refine Control.line (d := Y) ?_ ?_
    · intro t u
      exact (derivative_line k (hf.toRegular.add hx.toRegular) hw.toRegular t u).sub
        (((hasDerivAt_id' t).smul_const (D k f w u)).congr_deriv (one_smul ℝ _))
    intro t ht
    have ht' : Bound α B (t • w) := (hw.smul t).mono (by
      rw [Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left hw.nonneg ht.2)
    have h₁ : Bound α (R+1) (f+x+t • w) :=
      ((hf.add hx).add ht').mono (by linarith)
    have h₂ : Bound α (δ+B) (f+x+t • w - f) := by
      rw [add_assoc,add_sub_cancel_left]
      exact hx.add ht'
    exact h h₁ (hf.mono (by linarith)) h₂ hw
  simpa only [Q,one_smul,zero_smul,sub_zero,add_zero,sub_right_comm] using he

end ChristoffelMinkowski.Zhang
