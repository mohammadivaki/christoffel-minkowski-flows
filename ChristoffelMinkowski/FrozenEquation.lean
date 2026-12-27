/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in Vendor/PaperLib/LICENSE.
Authors: The PaperLib contributors
Adapted here from PaperLib.Analysis.PDE.EvansKrylov.SchauderStep.
The changes separate the linear estimate from differentiation of
the equation and allow a time-dependent Hölder multiplier.
-/
module

public import ChristoffelMinkowski.FrozenExpr
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# The equation for a spatial derivative

We differentiate on each fixed time slice. The leading coefficients
are the derivatives with respect to the Hessian. The remainder
for a derivative of order m involves derivatives up to order m+1.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ}

variable {Ω K : Set (Jets n)} {k j : ℕ} {u : Scalar n} {z : Space n × ℝ} {c : ℝ}
    {G : Jets n → ℝ} {R : Expression n}

variable {l : List (Fin n)} {t : ℝ} {U : Set (Space n)}

def dx (i : Fin n) (f : Space n × ℝ → ℝ) (z : Space n × ℝ) :=
  parDeriv [Sum.inl i] f z

theorem dx_add {f g : Space n × ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (i : Fin n) :
    dx i (fun q => f q + g q) z = dx i f z + dx i g z := by
  simp only [dx,parDeriv]
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.fun_add
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv,_root_.add_apply]

theorem dx_mul {f g : Space n × ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (i : Fin n) :
    dx i (fun q => f q * g q) z = f z * dx i g z + g z * dx i f z := by
  simp only [dx,parDeriv]
  rw [((hf.differentiableAt (by simp)).hasFDerivAt.fun_mul
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv,_root_.add_apply,
    _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]

theorem dx_sum {f : Fin n → Space n × ℝ → ℝ}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) z) (i : Fin n) :
    dx i (fun q => ∑ j, f j q) z = ∑ j, dx i (f j) z := by
  simp only [dx,parDeriv]
  rw [(HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    ((hf j).differentiableAt (by simp)).hasFDerivAt).fderiv,_root_.sum_apply]

def dt (l : List (Fin n)) (u : Scalar n) :=
  parDeriv (Sum.inr () :: spatial l) (uncurry u)

theorem dx_dt (hu : ContDiffAt ℝ ∞ (uncurry u) z) (i : Fin n) (l : List (Fin n)) :
    dt (i::l) u z = dx i (dt l u) z :=
  parDeriv_perm (List.Perm.swap (Sum.inl i) (Sum.inr ()) (spatial l)) hu

theorem dx_second (hu : ContDiffAt ℝ ∞ (uncurry u) z) (i a b : Fin n) (l : List (Fin n)) :
    dx i (partials (a::b::l) u) z = partials (a::b::i::l) u z :=
  parDeriv_perm ((List.Perm.swap (Sum.inl a) (Sum.inl i) (Sum.inl b :: spatial l)).trans
    (List.Perm.cons (Sum.inl a) (List.Perm.swap (Sum.inl b) (Sum.inl i) (spatial l)))) hu

def leading (G : Jets n → ℝ) (l : List (Fin n)) : Expression n :=
  fun c u z => ∑ a, ∑ b, lin G (jet c u z) a b * partials (a::b::l) u z

theorem leading_expr (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (l : List (Fin n)) :
    Expr Ω (l.length+2) (leading G l) :=
  Expr.sum Finset.univ fun a _ => Expr.sum Finset.univ fun b _ =>
    .mul (.comp _ (lin_smooth ho hG a b) _) (.deriv (a::b::l) (by simp))

theorem dx_leading (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (i : Fin n) (hl : l ≠ []) :
    ∃ B, Expr Ω (l.length+2) B ∧
      ∀ (c : ℝ) (u : Scalar n) (z : Space n × ℝ), ContDiffAt ℝ ∞ (uncurry u) z →
        jet c u z ∈ Ω → dx i (leading G l c u) z = leading G (i::l) c u z + B c u z := by
  choose B hB he using fun a b => (Expr.comp _ (lin_smooth ho hG a b) 0).diff ho i
  have hh : 1 ≤ l.length := List.length_pos_iff_ne_nil.mpr hl
  refine ⟨_, Expr.sum Finset.univ fun a _ => Expr.sum Finset.univ fun b _ =>
    .mul ((hB a b).mono (by omega)) (.deriv (a::b::l) (by simp)),?_⟩
  intro c u z hu hj
  let A (a b) (w : Space n × ℝ) := linEntry G a b (jet c u w)
  have hc (a b) : ContDiffAt ℝ ∞ (A a b) z :=
    (Expr.comp _ (lin_smooth ho hG a b) 0).smooth ho hu hj
  have hp (a b) : ContDiffAt ℝ ∞ (partials (a::b::l) u) z := parDeriv_contDiffAt hu
  let V (a b) (w : Space n × ℝ) := A a b w * partials (a::b::l) u w
  have hv (a b) : ContDiffAt ℝ ∞ (V a b) z := (hc a b).mul (hp a b)
  have hv' (a) : ContDiffAt ℝ ∞ (fun w => ∑ b, V a b w) z :=
    ContDiffAt.sum fun b _ => hv a b
  unfold leading
  change dx i (fun q => ∑ j, ∑ b, V j b q) z = _
  rw [dx_sum hv',← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dx_sum (hv a),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : dx i (A a b) z = B a b c u z := he a b c u z hu hj
  unfold V
  rw [dx_mul (hc a b) (hp a b),dx_second hu,h,mul_comm (partials _ u z)]
  rfl


theorem differentiate (hU : IsOpen U) (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω)
    (hl : l ≠ []) :
    ∃ B, Expr Ω (l.length+1) B ∧ ∀ (u : Scalar n) (c t : ℝ),
      (∀ x ∈ U, ContDiffAt ℝ ∞ (uncurry u) (x,t)) →
      (∀ x ∈ U, jet c u (x,t) ∈ Ω) →
      (∀ x ∈ U, deriv (u x) t = G (jet c u (x,t))) →
      ∀ x ∈ U, dt l u (x,t) = leading G l c u (x,t) + B c u (x,t) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons i l ih =>
    by_cases h : l = []
    · subst l
      refine ⟨_,remainder_expr ho hG i,fun u c t hu hj hp x hx => ?_⟩
      have hf : ContDiffAt ℝ ∞ (dt [] u) (x,t) := parDeriv_contDiffAt (hu x hx)
      have hg := hG.contDiffAt (ho.mem_nhds (hj x hx))
      have he (y) (hy : y ∈ U) : dt [] u (y,t) = G (jet c u (y,t)) :=
        (parDeriv_inr_uncurry (hu y hy)).trans (hp y hy)
      rw [dx_dt (hu x hx)]
      apply (agree_on_slice hU hx hf (hg.comp (x,t) (jet_smooth (hu x hx) c)) he i).trans
      rw [Function.comp_def,partial_comp (hu x hx) hg i,add_comm]
      unfold leading
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      exact congrArg (_ * ·) (dx_second (hu x hx) i a b [])
    · obtain ⟨R,hR,he⟩ := ih h
      obtain ⟨S,hS,he'⟩ := hR.diff ho i
      obtain ⟨B,hB,hb⟩ := dx_leading ho hG i h
      have hh := List.length_pos_iff_ne_nil.mpr h
      have h₀ : max (l.length+1+1) 3 ≤ (i::l).length+1 := by rw [List.length_cons]; omega
      refine ⟨_,.add hB (hS.mono h₀),fun u c t hu hj hp x hx => ?_⟩
      have hf : ContDiffAt ℝ ∞ (dt l u) (x,t) := parDeriv_contDiffAt (hu x hx)
      have hg := (leading_expr ho hG l).smooth ho (hu x hx) (hj x hx)
      have hr := hR.smooth ho (hu x hx) (hj x hx)
      rw [dx_dt (hu x hx)]
      apply (agree_on_slice hU hx hf (hg.add hr) (he u c t hu hj hp) i).trans
      change dx i (fun q => leading G l c u q + R c u q) (x,t) = _
      rw [dx_add hg hr,hb c u _ (hu x hx) (hj x hx),
        show dx i (R c u) (x,t) = S c u (x,t) from he' _ _ _ (hu x hx) (hj x hx),add_assoc]

end ChristoffelMinkowski.SpatialSchauder
