/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in Vendor/PaperLib/LICENSE.
Authors: The PaperLib contributors
Adapted here from PaperLib.Analysis.PDE.EvansKrylov.SchauderStep.
The changes separate the linear estimate from differentiation of
the equation and allow a time-dependent Hölder multiplier.
-/
module

public import ChristoffelMinkowski.FrozenJet
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# Spatial derivatives of the equation

An expression of order k involves smooth functions of the two-jet
and products of spatial derivatives of order at most k. A spatial
derivative increases the order to at most max (k+1) 3.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ}

abbrev Expression (n : ℕ) := ℝ → Scalar n → Space n × ℝ → ℝ

inductive Expr (Ω : Set (Jets n)) : ℕ → Expression n → Prop
  | comp (G : Jets n → ℝ) (hG : ContDiffOn ℝ ∞ G Ω) (k : ℕ) :
      Expr Ω k (fun c u z => G (jet c u z))
  | deriv (l : List (Fin n)) {k : ℕ} (hl : l.length ≤ k) :
      Expr Ω k (fun _ u z => partials l u z)
  | add {k R₁ R₂} (h₁ : Expr Ω k R₁) (h₂ : Expr Ω k R₂) :
      Expr Ω k (fun c u z => R₁ c u z + R₂ c u z)
  | mul {k R₁ R₂} (h₁ : Expr Ω k R₁) (h₂ : Expr Ω k R₂) :
      Expr Ω k (fun c u z => R₁ c u z * R₂ c u z)

variable {Ω K : Set (Jets n)} {k j : ℕ} {u : Scalar n} {z : Space n × ℝ} {c : ℝ}
    {G : Jets n → ℝ} {R : Expression n}

theorem Expr.mono (h : Expr Ω k R) (hle : k ≤ j) : Expr Ω j R := by
  induction h with
  | comp G hG _ => exact .comp G hG j
  | deriv l hl => exact .deriv l (hl.trans hle)
  | add _ _ h₁ h₂ => exact .add (h₁ hle) (h₂ hle)
  | mul _ _ h₁ h₂ => exact .mul (h₁ hle) (h₂ hle)

theorem Expr.sum {ι : Type*} (s : Finset ι) {A : ι → Expression n}
    (h : ∀ i ∈ s, Expr Ω k (A i)) : Expr Ω k (fun c u z => ∑ i ∈ s, A i c u z) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Expr.comp (Ω := Ω) (fun _ => (0 : ℝ)) contDiffOn_const k
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Expr.smooth (h : Expr Ω k R) (ho : IsOpen Ω) (hu : ContDiffAt ℝ ∞ (uncurry u) z)
    (hj : jet c u z ∈ Ω) : ContDiffAt ℝ ∞ (R c u) z := by
  induction h with
  | comp G hG _ => exact (hG.contDiffAt (ho.mem_nhds hj)).comp z (jet_smooth hu c)
  | deriv _ _ => exact parDeriv_contDiffAt hu
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

def remainder (G : Jets n → ℝ) (i : Fin n) : Expression n :=
  fun c u z => fderiv ℝ G (jet c u z) (EuclideanSpace.single i 1,0,0,0,0) +
    fderiv ℝ G (jet c u z) (0,0,1,0,0) * partials [i] u z +
    ∑ j : Fin n, fderiv ℝ G (jet c u z) (0,0,0,EuclideanSpace.single j 1,0) *
      partials [i,j] u z

theorem remainder_expr (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (i : Fin n) :
    Expr Ω 2 (remainder G i) :=
  .add (.add (.comp _ (contDiffOn_fderiv_const ho hG _) 2)
    (.mul (.comp _ (contDiffOn_fderiv_const ho hG _) 2) (.deriv [i] (by simp))))
    (Expr.sum Finset.univ fun j _ => .mul (.comp _ (contDiffOn_fderiv_const ho hG _) 2)
      (.deriv [i,j] (by simp)))

def linEntry (G : Jets n → ℝ) (i j : Fin n) (q : Jets n) := lin G q i j

theorem lin_smooth (ho : IsOpen Ω) (hG : ContDiffOn ℝ ∞ G Ω) (i j : Fin n) :
    ContDiffOn ℝ ∞ (linEntry G i j) Ω :=
  contDiffOn_fderiv_const ho hG (jetEmbR i j)

theorem Expr.diff (h : Expr Ω k R) (ho : IsOpen Ω) (i : Fin n) :
    ∃ R', Expr Ω (max (k+1) 3) R' ∧
      ∀ (c : ℝ) (u : Scalar n) (z : Space n × ℝ), ContDiffAt ℝ ∞ (uncurry u) z →
        jet c u z ∈ Ω → parDeriv [Sum.inl i] (R c u) z = R' c u z := by
  induction h with
  | comp G hG k =>
    refine ⟨_, .add ((remainder_expr ho hG i).mono (by omega))
      (Expr.sum Finset.univ fun a _ => Expr.sum Finset.univ fun b _ =>
        .mul (.comp _ (lin_smooth ho hG a b) _) (.deriv [i,a,b] (by simp))),?_⟩
    exact fun _ _ _ hu hj => partial_comp hu (hG.contDiffAt (ho.mem_nhds hj)) i
  | deriv l hl =>
    exact ⟨_,.deriv (i::l) (by simp only [List.length_cons]; omega),fun _ _ _ _ _ => rfl⟩

  | @add k R₁ R₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨R₁',hR₁',he₁⟩ := ih₁
    obtain ⟨R₂',hR₂',he₂⟩ := ih₂
    refine ⟨_, .add hR₁' hR₂',fun c u z hu hj => ?_⟩
    change fderiv ℝ (fun w => R₁ c u w + R₂ c u w) z (EuclideanSpace.single i 1,0) = _
    rw [(((h₁.smooth ho hu hj).differentiableAt (by simp)).hasFDerivAt.fun_add
      ((h₂.smooth ho hu hj).differentiableAt (by simp)).hasFDerivAt).fderiv,_root_.add_apply]
    exact congrArg₂ (· + ·) (he₁ c u z hu hj) (he₂ c u z hu hj)
  | @mul k R₁ R₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨R₁',hR₁',he₁⟩ := ih₁
    obtain ⟨R₂',hR₂',he₂⟩ := ih₂
    refine ⟨_,.add (.mul (h₁.mono (by omega)) hR₂') (.mul (h₂.mono (by omega)) hR₁'),
      fun c u z hu hj => ?_⟩
    change fderiv ℝ (fun w => R₁ c u w * R₂ c u w) z (EuclideanSpace.single i 1,0) = _
    rw [(((h₁.smooth ho hu hj).differentiableAt (by simp)).hasFDerivAt.fun_mul
      ((h₂.smooth ho hu hj).differentiableAt (by simp)).hasFDerivAt).fderiv,_root_.add_apply,
      _root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
    exact congrArg₂ (· + ·) (congrArg _ (he₂ c u z hu hj)) (congrArg _ (he₁ c u z hu hj))

end ChristoffelMinkowski.SpatialSchauder
