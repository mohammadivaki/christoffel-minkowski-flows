module

public import ChristoffelMinkowski.RadialRegularity
import Mathlib.Tactic.Linarith

/-!
# The Bellman extension in the proof of Lemma 6.2

We extend the operator in (6.4) by taking the infimum of its affine
supporting functions. The first two radial variables are fixed.
The negative sign in the ellipticity inequalities comes from the
coefficient of the Hessian in the second fundamental form.
-/

@[expose] public section
noncomputable section

open Set Metric
namespace ChristoffelMinkowski.Continuation
open Spherical Regularity

structure Bellman (n : ℕ) (l L : ℝ) where
  op : Directions n → Mat n → ℝ
  concave : ∀ y A B, ∀ t ∈ Icc (0 : ℝ) 1,
    t * op y A + (1-t) * op y B ≤ op y (t • A + (1-t) • B)
  elliptic : ∀ y A (q : Fin n → ℝ),
    op y A - op y (A + rankOne q) ∈ Icc (l * ∑ j, q j ^ 2) (L * ∑ j, q j ^ 2)

/-- Tangent planes in the cone of admissible Hessians. -/
structure Planes (n : ℕ) (l L : ℝ) where
  admissible : Directions n → Set (Mat n)
  nonempty : ∀ y, (admissible y).Nonempty
  value : Directions n → Mat n → ℝ
  slope : Directions n → Mat n → Mat n →ₗ[ℝ] ℝ
  supporting : ∀ y, ∀ A ∈ admissible y, ∀ B ∈ admissible y,
    value y A ≤ value y B + slope y B (A - B)
  lower : ∀ y A, ∃ d : ℝ, ∀ B ∈ admissible y, d ≤ value y B + slope y B (A - B)
  elliptic : ∀ y, ∀ B ∈ admissible y, ∀ q : Fin n → ℝ,
    -(slope y B (rankOne q)) ∈ Icc (l * ∑ j, q j ^ 2) (L * ∑ j, q j ^ 2)

namespace Planes

variable {n : ℕ} {l L : ℝ} (P : Planes n l L)

def affine (y : Directions n) (B A : Mat n) := P.value y B + P.slope y B (A - B)
def extension (y : Directions n) (A : Mat n) :=
  ⨅ B : P.admissible y, P.affine y B.val A

theorem le_plane (y : Directions n) (B A : Mat n) (hb : B ∈ P.admissible y) :
    P.extension y A ≤ P.affine y B A := by
  obtain ⟨d, hd⟩ := P.lower y A
  have hc : BddBelow (range fun C : P.admissible y => P.affine y C.val A) := by
    refine ⟨d, ?_⟩
    rintro _ ⟨C, rfl⟩
    exact hd C.val C.prop
  exact ciInf_le hc (⟨B,hb⟩ : P.admissible y)

theorem le_extension (y : Directions n) (A : Mat n) {d : ℝ}
    (hd : ∀ B ∈ P.admissible y, d ≤ P.affine y B A) : d ≤ P.extension y A := by
  have : Nonempty (P.admissible y) := (P.nonempty y).coe_sort
  exact le_ciInf (fun B => hd B.val B.prop)

theorem agrees (y : Directions n) (A : Mat n) (ha : A ∈ P.admissible y) :
    P.extension y A = P.value y A :=
  le_antisymm (by simpa only [affine, sub_self, map_zero, add_zero] using P.le_plane y A A ha)
    (P.le_extension y A (P.supporting y A ha))

def bellman : Bellman n l L where
  op := P.extension
  concave := by
    intro y A B t ht
    apply P.le_extension
    intro C hc
    refine (add_le_add (mul_le_mul_of_nonneg_left (P.le_plane y C A hc) ht.1)
      (mul_le_mul_of_nonneg_left (P.le_plane y C B hc) (sub_nonneg.mpr ht.2))).trans_eq ?_
    simp only [affine, map_sub, map_add, map_smul, smul_eq_mul]
    ring
  elliptic := by
    intro y A q
    constructor
    · rw [le_sub_iff_add_le]
      apply P.le_extension
      intro C hc
      have hh := P.le_plane y C (A + rankOne q) hc
      simp only [affine, map_sub, map_add] at hh ⊢
      linarith only [hh, (P.elliptic y C hc q).1]
    · rw [sub_le_comm]
      apply P.le_extension
      intro C hc
      have hh := P.le_plane y C A hc
      simp only [affine, map_sub, map_add] at hh ⊢
      linarith only [hh, (P.elliptic y C hc q).2]

end Planes
end ChristoffelMinkowski.Continuation
