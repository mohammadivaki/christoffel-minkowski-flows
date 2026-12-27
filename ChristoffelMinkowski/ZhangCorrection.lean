module

public import ChristoffelMinkowski.ZhangIteration

/-!
# Linear and nonlinear corrections using the same inverse
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {R A B L δ : ℝ}

theorem linear_local (k : ℕ) (g : Ambient n → ℝ) (p : Directions n → ℝ) :
    Local (fun x => p - D k g x) := by
  intro u
  let T := fderiv ℝ (elemSymmMatrix (N := n+1) k) (hessianMatrix g u.val)
  refine ⟨fun M => p u - T M, continuous_const.sub T.continuous,fun _ _ => rfl⟩

theorem prescribed_local (k : ℕ) (hf : Regular f) (p : Directions n → ℝ) :
    Local (fun x => p - P k (f+x)) := by
  intro u
  refine ⟨fun M => p u - elemSymmMatrix k (hessianMatrix f u.val + M),
    continuous_const.sub ((Hessian.density_smooth k).continuous.comp
      (continuous_const.add continuous_id)),fun x hx => ?_⟩
  simp only [Pi.sub_apply,P,hessian_add hf hx]

theorem linear_correction (α R : ℝ) (k n : ℕ) (hA : 0 < A) :
    ∃ δ > 0, ∀ {f g : Ambient n → ℝ}, Bound α R f → Solvable α k f → Estimate α A k f →
      Bound α R g → Bound α δ (f-g) →
      ∀ {p : Directions n → ℝ} {B : ℝ}, Even p → Control α B p →
        Improves α (2*A*B) A B (fun x => p - D k g x) := by
  obtain ⟨L,hL,h⟩ := derivative_variation α R k n
  let δ := (2*L*A)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro f g hf hs he hg hfg p B hp hc
  constructor
  · simpa only [D_zero,sub_zero] using hc
  intro x d r hx hr _
  obtain ⟨w,hw,hw'⟩ :=
    hs.correct he (hp.sub (D_even k hg.toRegular hx.toRegular)) hr
  refine ⟨w,hw,?_⟩
  have hh : L * δ * (A * r) = r/2 := by
    unfold δ
    field_simp
  have hc' := h hf hg hfg hw
  rw [hw',hh] at hc'
  rw [D_add k _ hx.toRegular hw.toRegular,← sub_sub]
  exact hc'

theorem prescribed_correction (hA : 0 < A) (hf : Bound α R f)
    (hs : Solvable α k f) (he : Estimate α A k f) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, η ≤ ε ∧ ∃ B > 0, 2*A*B ≤ η ∧
      ∀ p : Directions n → ℝ, Even p → Control α B (p - P k f) →
        Improves α η A B (fun x => p - P k (f+x)) := by
  obtain ⟨L,hL,h⟩ := density_remainder α R k n
  let η := min ε (min 1 (2*L*A)⁻¹)
  have hη : 0 < η := by unfold η; positivity
  have h₁ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : η ≤ (2*L*A)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,min_le_left _ _,η/(2*A),by positivity,
    (mul_div_cancel₀ _ (by positivity : 2*A ≠ 0)).le,?_⟩
  intro p hp hc
  constructor
  · simpa only [add_zero] using hc
  intro x d r hx hr hd
  obtain ⟨w,hw,hw'⟩ :=
    hs.correct he (hp.sub (P_even k (hf.toRegular.add hx.toRegular))) hr
  have ht := (h hf hx hw (hd.trans h₁)).neg
  have hsmall : L * (d + A*r) * (A*r) ≤ r/2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hd.trans h₂) hL.le) hw.nonneg).trans_eq ?_
    field_simp
  have hh : p - P k (f+(x+w)) = -(P k (f+x+w) - P k (f+x) - D k f w) := by
    rw [hw',← add_assoc]
    abel
  exact ⟨w,hw,hh.symm ▸ ht.mono hsmall⟩

end ChristoffelMinkowski.Zhang
