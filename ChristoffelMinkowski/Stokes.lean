module

public import ChristoffelMinkowski.NewtonField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Stokes' theorem for the Newton fields

Rotate the normal and the frame in a principal two-plane. The moving
frame is parallel to first order. Its position and velocity at zero agree
with the affine paths used for the Codazzi computation. Consequently the
divergence computed there is the tangent trace of the derivative of the
smooth field, and its integral is zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Newton

variable {n : ℕ}

private theorem tensor_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → Mat n} {x : E} (h : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z i j) x)
    (k : ℕ) (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => tensor k (A z) i j) x := by
  induction k generalizing i j with
  | zero => exact contDiffAt_const
  | succ k ih =>
    have hd (p q) : ContDiffAt ℝ ∞ (fun z => step (tensor k (A z)) (A z) p q) x :=
      ContDiffAt.sum fun m _ => (ih p m).mul (h m q)
    have hc : ContDiffAt ℝ ∞ (fun z => scalar k (tensor k (A z)) (A z)) x :=
      (ContDiffAt.sum fun m _ => hd m m).div_const _
    by_cases he : i = j
    · simp only [tensor, he, ite_true]
      exact hc.sub (hd j j)
    · simp only [tensor, he, ite_false]
      exact contDiffAt_const.sub (hd i j)

private abbrev State (n : ℕ) := Ambient n × (Fin n → Ambient n)

private def value (s : Ambient n → ℝ) (k : ℕ) (f g : Ambient n → ℝ)
    (i : Fin n) (z : State n) :=
  ∑ j, f z.1 * tensor k (fun p q => form s z.1 (z.2 p) (z.2 q)) i j *
    fderiv ℝ g z.1 (z.2 j)

private theorem value_smooth {s f g : Ambient n → ℝ} (k : ℕ)
    (hs : Smooth s) (hf : Smooth f) (hg : Smooth g) (u : Directions n)
    (a : Fin n → Ambient n) (i : Fin n) :
    ContDiffAt ℝ ∞ (value s k f g i) (u.val,a) := by
  let z : State n := (u.val,a)
  let A := fun y : State n => fun p q => form s y.1 (y.2 p) (y.2 q)
  have hc : ContDiffAt ℝ ∞ (fun y : State n => y.1) z := by fun_prop
  have ha (j) : ContDiffAt ℝ ∞ (fun y : State n => y.2 j) z := by fun_prop
  have hd := (hs u).fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hA (p q) : ContDiffAt ℝ ∞ (fun y => A y p q) z :=
    (((he.comp z hc).clm_apply (ha q)).clm_apply (ha p)).add
      ((((hs u).comp z hc).sub ((hd.comp z hc).clm_apply hc)).mul ((ha p).inner ℝ (ha q)))
  have hG := ((hg u).fderiv_right (m := ∞) (by simp)).comp z hc
  exact ContDiffAt.sum fun j _ =>
    (((hf u).comp z hc).mul (tensor_smooth hA k i j)).mul (hG.clm_apply (ha j))

private theorem deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : E → ℝ} {x v : E} {p q : ℝ → E} (hQ : ContDiffAt ℝ ∞ Q x)
    (hp : HasDerivAt p v 0) (hq : HasDerivAt q v 0) (ep : p 0 = x) (eq : q 0 = x) :
    deriv (Q ∘ p) 0 = deriv (Q ∘ q) 0 := by
  have hd := (hQ.differentiableAt (by simp)).hasFDerivAt
  have hp' : HasFDerivAt Q (fderiv ℝ Q x) (p 0) := ep.symm ▸ hd
  have hq' : HasFDerivAt Q (fderiv ℝ Q x) (q 0) := eq.symm ▸ hd
  rw [(hp'.comp_hasDerivAt 0 hp).deriv, (hq'.comp_hasDerivAt 0 hq).deriv]

variable (B : WeakLimit.Support (Ambient n) n) (u : Directions n)
  (k : ℕ) {f g : Ambient n → ℝ}

theorem flux_direction (hf : Smooth f) (hg : Smooth g) (i : Fin n) :
    deriv (alongFlux B u k f g i) 0 =
      ⟪fderiv ℝ (field B.s k f g) u.val (direction B u i),direction B u i⟫ := by
  let x := u.val
  let a := direction B u
  let z := a i
  let X := field B.s k f g
  let p : ℝ → State n := fun t => (x + t • z, fun j => move x z (a j) t)
  let q : ℝ → State n := fun t => (rotate x z t x, fun j => rotate x z t (a j))
  let v : State n := (z, fun j => (-⟪z,a j⟫) • x)
  let Q := value B.s k f g i
  have ha : Frame x a := Frame.of_basis B u
  have hz : ‖z‖ = 1 := (basis B u).norm_eq_one i
  have hxz : ⟪x,z⟫ = 0 := ha.normal i
  have ep : p 0 = (x,a) := by simp [p]
  have eq : q 0 = (x,a) := by simp [q]
  have hp : HasDerivAt p v 0 := by
    have hl : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const z).const_add x
    have hp' : HasDerivAt (fun t => fun j => move x z (a j) t) v.2 0 := by
      rw [hasDerivAt_pi]
      exact fun j => move_deriv x z (a j)
    exact hl.prodMk hp'
  have hr : HasDerivAt (fun t => rotate x z t x) z 0 := by
    apply (rotate_deriv x z 0 x).congr_deriv
    rw [velocity_zero, generator, real_inner_self_eq_norm_sq, ha.unit, one_pow, one_smul,
      real_inner_comm x z, hxz, zero_smul, sub_zero]
  have hb (j) : HasDerivAt (fun t => rotate x z t (a j)) ((-⟪z,a j⟫) • x) 0 := by
    apply (rotate_deriv x z 0 (a j)).congr_deriv
    rw [velocity_zero, generator, ha.normal, zero_smul, zero_sub, neg_smul]
  have hq' : HasDerivAt (fun t => fun j => rotate x z t (a j)) v.2 0 := by
    rw [hasDerivAt_pi]
    exact hb
  have hq : HasDerivAt q v 0 := hr.prodMk hq'
  have he : Q ∘ q = (fun t => ⟪X (rotate x z t x),rotate x z t z⟫) := by
    funext t
    exact ((ha.map (rotation ha.unit hz hxz t)).field_inner B.s k f g i).symm
  have hX : HasFDerivAt X (fderiv ℝ X x) (rotate x z 0 x) := by
    rw [rotate_zero]
    exact ((field_smooth B.smooth k hf hg u).differentiableAt (by simp)).hasFDerivAt
  change deriv (Q ∘ p) 0 = ⟪fderiv ℝ X x z,z⟫
  rw [deriv_eq (value_smooth k B.smooth hf hg u a i) hp hq ep eq, he]
  have hY := (hX.comp_hasDerivAt 0 hr).inner ℝ (hb i)
  apply (hY.congr_deriv _).deriv
  have hN : ⟪x,X x⟫ = 0 := ha.field_normal B.s k f g
  simp only [Function.comp_apply, rotate_zero, real_inner_smul_right, real_inner_comm x (X x),
    hN, mul_zero, zero_add]
  rfl

theorem flux_trace (hf : Smooth f) (hg : Smooth g) :
    fluxDiv B u k f g = sphereTrace u.val (fderiv ℝ (field B.s k f g) u.val) := by
  rw [(Frame.of_basis B u).trace]
  exact Finset.sum_congr rfl fun i _ => flux_direction B u k hf hg i

/-- The Newton fields satisfy Stokes' theorem in every dimension. -/
theorem stokes (n : ℕ) : Stokes n := by
  intro B k f g hf hg
  simp_rw [fun u => flux_trace B u k hf hg]
  exact integral_trace (field_smooth B.smooth k hf hg)
    (fun u => (Frame.of_basis B u).field_normal B.s k f g)

end ChristoffelMinkowski.Spherical.Newton
