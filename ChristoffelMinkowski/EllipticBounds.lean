module

public import ChristoffelMinkowski.EllipticData
public import ChristoffelMinkowski.EllipticInterior
import Mathlib.Tactic.Linarith

/-!
# Compact subsets of the equation on the product

The gradient records the point of contact and the parameters of
Lemma 7.1. The radius bounds and the lower bound on the density
control the Hessians in a compact subset of the open cone.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Continuation TauCeti.PDE

variable {n k : ℕ} {R δ l L : ℝ} {a : Param n} {P : Set (Param n)}
  {φ : Ambient n → ℝ} {x : E n} {B : WeakLimit.Support (Ambient n) n}

def annulus (n : ℕ) := {x : E n | point n x ∈ tube n ∧ ‖x‖ < 2}

def sectionSet (n : ℕ) := lift n '' sphere (0 : Ambient n) 1

def points (n : ℕ) := closedBall (0 : E n) 2 ∩ {x | 1/2 ≤ ‖point n x‖}

def gradients (R : ℝ) (P : Set (Param n)) :=
  (split n).symm '' (closedBall (0 : Ambient n) (2*R) ×ˢ P)

theorem annulus_open (n : ℕ) : IsOpen (annulus n) :=
  ((tube_open n).preimage (point n).continuous).inter (isOpen_lt continuous_norm continuous_const)

theorem section_compact (n : ℕ) : IsCompact (sectionSet n) :=
  (isCompact_sphere _ _).image (lift n).continuous

@[simp] theorem norm_lift (w : Ambient n) : ‖lift n w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_lift,point_lift,real_inner_self_eq_norm_sq]

theorem section_sub (n : ℕ) : sectionSet n ⊆ annulus n := by
  rintro _ ⟨w, hw, rfl⟩
  have hn := norm_eq_of_mem_sphere (⟨w,hw⟩ : Directions n)
  exact ⟨by rw [point_lift]; exact tube_sphere n hw,by rw [norm_lift,hn]; norm_num⟩

theorem points_compact (n : ℕ) : IsCompact (points n) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (point n).continuous.norm)

theorem annulus_sub (n : ℕ) : annulus n ⊆ points n :=
  fun _ h => ⟨mem_closedBall_zero_iff.mpr h.2.le,h.1.1.le⟩

theorem gradients_compact (R : ℝ) (hP : IsCompact P) : IsCompact (gradients R P) :=
  ((isCompact_closedBall _ _).prod hP).image (split n).symm.continuous

theorem in_domain (hP : P ⊆ admissible k φ) (R : ℝ) :
    points n ×ˢ gradients R P ⊆ domain k φ := by
  rintro ⟨w,p⟩ ⟨hw,⟨⟨v,a⟩,⟨_,ha⟩,rfl⟩⟩
  have hn : 0 < ‖point n w‖ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) hw.2
  exact mem_domain (norm_pos_iff.mp hn) (by
    change parameter n (join v a) ∈ _
    rw [parameter_join]; exact hP ha)

theorem gradient_mem (hs : B.Strict) (ha : a ∈ P) (h : GuanMa.Control k R l L B)
    (hx : x ∈ annulus n) : gradient (f B a) x ∈ gradients R P := by
  have hn := tube_ne hx.1
  let u : Directions n := ⟨_,unit_mem hn⟩
  have hm := (B.body_support hs).subset_ball ((B.positive u).le.trans (h.value u))
    h.value (B.gauss_mem (B.body_support hs) u)
  rw [first B a hs hn]
  exact ⟨(B.gauss u.val,a),⟨hm,ha⟩,rfl⟩

theorem euler (hs : B.Strict) (hx : x ∈ annulus n) (a : Param n) :
    f B a x = ⟪gradient (f B a) x,x⟫ := by
  have hn := tube_ne hx.1
  let u : Directions n := ⟨_,unit_mem hn⟩
  rw [first B a hs hn,inner_join,f,Cone.support]
  congr 1
  rw [← show ⟪B.gauss (unit (point n x)), unit (point n x)⟫ =
    B.s (unit (point n x)) from B.gauss_normal u,← real_inner_smul_right,Cone.norm_unit hn]

theorem matrix_mem (hs : B.Strict) (he : B.Solves k (data k φ a))
    (h : GuanMa.Control k R l L B) (hd : ∀ u : Directions n, δ ≤ data k φ a u.val)
    (hx : x ∈ annulus n) : hessianMatrix (f B a) x ∈ matrices (dim n) n k δ R := by
  have hn := tube_ne hx.1
  let u : Directions n := ⟨_,unit_mem hn⟩
  exact ⟨(frame B u,B.radii u,‖point n x‖),⟨frame_mem B u,
    ⟨fun i _ => ⟨(hs u i).le,h.radius u i⟩, (hd u).trans_eq (he u).symm⟩,
    Ioo_subset_Icc_self hx.1⟩,(matrix B u a hs hn rfl).symm⟩

theorem stationary_equation (hk : 0 < k) (hkn : k ≤ n)
    (hs : B.Strict) (he : B.Solves k (data k φ a)) (hx : x ∈ annulus n) :
    Hessian.root k (hessianMatrix (f B a) x) = rhs k φ (x,gradient (f B a) x) := by
  have hn := tube_ne hx.1
  let u : Directions n := ⟨_,unit_mem hn⟩
  have hr := (norm_pos_iff.mpr hn)
  have he' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Hessian.root,density_hessian B a hs hn u rfl hkn,
    Real.mul_rpow (by positivity) (pk_pos hkn (hs u)).le, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), mul_inv_cancel₀ he',Real.rpow_one,he u,
    first B a hs hn]
  simp only [rhs,parameter_join]
  rfl

end ChristoffelMinkowski.Spherical.ProductSupport
