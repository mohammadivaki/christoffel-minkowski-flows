module

public import ChristoffelMinkowski.ZhangVariation

/-!
# Successive approximations in the even Hölder classes
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {R A B : ℝ} {F : (Ambient n → ℝ) → Directions n → ℝ}

/-- The residual at one direction depends continuously on the Hessian
of the perturbation there. -/
def Local (F : (Ambient n → ℝ) → Directions n → ℝ) : Prop :=
  ∀ u, ∃ Φ : Mat n → ℝ, Continuous Φ ∧
    ∀ x, Regular x → F x u = Φ (hessianMatrix x u.val)

/-- At each step we solve the linearized equation and reduce the error
by a factor of two. The derivative is taken at a fixed support. -/
structure Improves (α R A B : ℝ) (F : (Ambient n → ℝ) → Directions n → ℝ) : Prop where
  start : Control α B (F 0)
  next : ∀ {x : Ambient n → ℝ} {d r : ℝ}, Bound α d x → Control α r (F x) →
    d + A*r ≤ R → ∃ w, Bound α (A*r) w ∧ Control α (r/2) (F (x+w))

theorem Improves.approximation (h : Improves α R A B F) (ha : 0 < A) (hr : 2*A*B ≤ R)
    (i : ℕ) :
    ∃ x, Bound α (R - 2*A*(B*((1:ℝ)/2)^i)) x ∧ Control α (B*((1:ℝ)/2)^i) (F x) := by
  induction i with
  | zero =>
    simp only [pow_zero,mul_one]
    exact ⟨0,(Bound.zero α n).mono (by linarith),h.start⟩
  | succ i ih =>
    obtain ⟨x,hx,hf⟩ := ih
    obtain ⟨w,hw,hy⟩ := h.next hx hf (by linarith [mul_nonneg ha.le hf.nonneg])
    rw [pow_succ,← mul_assoc B,show B*((1:ℝ)/2)^i*(1/2) = B*((1:ℝ)/2)^i/2 by ring]
    exact ⟨x+w,(hx.add hw).mono (by linarith),hy⟩

theorem Improves.sequence (h : Improves α R A B F) (ha : 0 < A) (hr : 2*A*B ≤ R) :
    ∃ x : ℕ → Ambient n → ℝ, (∀ i, Bound α R (x i)) ∧
      ∀ u, Tendsto (fun i => F (x i) u) atTop (𝓝 0) := by
  choose x hx hb using h.approximation ha hr
  refine ⟨x,fun i => (hx i).mono (sub_le_self _
    (mul_nonneg (by positivity) (hb i).nonneg)),fun u => ?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul B
  rw [mul_zero] at ht
  exact squeeze_zero_norm (fun i => (hb i).bound u) ht

/-- A right inverse on the even data with one common bound. -/
def Solvable (α : ℝ) (k : ℕ) (f : Ambient n → ℝ) : Prop :=
  ∀ {p : Directions n → ℝ} {B : ℝ}, Even p → Control α B p →
    ∃ g, Regular g ∧ D k f g = p

def Estimate (α A : ℝ) (k : ℕ) (f : Ambient n → ℝ) : Prop :=
  ∀ {g : Ambient n → ℝ} {B : ℝ}, Regular g → Control α B (D k f g) → Bound α (A*B) g

theorem Solvable.correct (h : Solvable α k f) (he : Estimate α A k f)
    (hp : Even p) (hc : Control α B p) : ∃ g, Bound α (A*B) g ∧ D k f g = p := by
  obtain ⟨g,hg,hg'⟩ := h hp hc
  exact ⟨g,he hg (hg' ▸ hc),hg'⟩

theorem Even.sub (hp : Even p) (hq : Even q) : Even (p-q) := by
  intro u
  rw [Pi.sub_apply,Pi.sub_apply,hp,hq]

end ChristoffelMinkowski.Zhang
