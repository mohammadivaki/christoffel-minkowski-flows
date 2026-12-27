module

public import ChristoffelMinkowski.SpeedDerivatives
public import ChristoffelMinkowski.RoundEllipticity

/-!
# The angular drift and the contracted difference of connections

In these formulas r denotes the reciprocal of the radial function. The
first term in C comes from the radial component of each principal
direction. The second comes from the acceleration in the Gauss formula.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Newton Evolution

variable {n k : ℕ} {u : Directions n} {a : Fin n → Ambient n} {g : Ambient n → ℝ}
  {φ : Ambient n → ℝ} {W : ℝ → Slice n} {P : Bounds} {t : ℝ}
  {z : Ambient n} {I : Set ℝ}

namespace Coeff

def N (r : ℝ) (ν : Ambient n) (a : Fin n → Ambient n) (j : Fin n) :=
  r * ⟪a j,ν⟫

def R (r : ℝ) (grad : Fin n → ℝ) (e a : Fin n → Ambient n) (j : Fin n) :=
  ∑ i, r * ⟪a j,e i⟫ * grad i

def C (r : ℝ) (x ν : Ambient n) (d κ : Fin n → ℝ) (e a : Fin n → Ambient n) (j : Fin n) :=
  ∑ i, d i * (-(2 * r ^ 2 * ⟪x,e i⟫) * ⟪a j,e i⟫ - κ i * N r ν a j)

def weights (r : ℝ) (d : Fin n → ℝ) (i : Fin n) := d i * r ^ 2

theorem angular (h : OnRays g) (ha : Frame u.val a) (r w : ℝ) (ν : Ambient n) :
    w * (r * fderiv ℝ g u.val ν) = ∑ j, w * N r ν a j * fderiv ℝ g u.val (a j) := by
  rw [h.expand ha ν]
  simp only [N,Finset.mul_sum,mul_assoc]

theorem raised (h : OnRays g) (ha : Frame u.val a)
    (r : ℝ) (grad : Fin n → ℝ) (e : Fin n → Ambient n) :
    (∑ i, r * fderiv ℝ g u.val (e i) * grad i) =
      ∑ j, R r grad e a j * fderiv ℝ g u.val (a j) := by
  unfold R
  conv_lhs => arg 2; ext i; rw [h.expand ha (e i)]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem connection (h : OnRays g) (ha : Frame u.val a)
    (r : ℝ) (ν : Ambient n) (d κ : Fin n → ℝ) (e : Fin n → Ambient n) :
    (∑ i, d i * (r ^ 2 * fderiv ℝ (fderiv ℝ g) u.val (e i) (e i) -
      κ i * (r * fderiv ℝ g u.val ν))) =
      (∑ i, weights r d i * fderiv ℝ (fderiv ℝ g) u.val
        (project u.val (e i)) (project u.val (e i))) +
      ∑ j, C r u.val ν d κ e a j * fderiv ℝ g u.val (a j) := by
  unfold C
  simp only [Finset.sum_mul]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.project_second u, h.expand ha (e i), h.expand ha ν]
  simp only [weights,N,Finset.mul_sum,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [mul_assoc (d i) (r ^ 2)]
  have he (j) : d i * (r ^ 2 * (2 * ⟪u.val,e i⟫ * (⟪a j,e i⟫ * fderiv ℝ g u.val (a j)))) =
      -(d i * (-(2 * r ^ 2 * ⟪u.val,e i⟫) * ⟪a j,e i⟫) * fderiv ℝ g u.val (a j)) := by ring
  have he' (j) : d i * (κ i * (r * (⟪a j,ν⟫ * fderiv ℝ g u.val (a j)))) =
      d i * (κ i * (r * ⟪a j,ν⟫)) * fderiv ℝ g u.val (a j) := by ring
  simp only [he,he',Finset.sum_neg_distrib]
  ring

end Coeff

def direction (ha : Frame u.val a) (i : Fin n) : Directions n :=
  ⟨a i, by rw [mem_sphere,dist_zero_right,ha.norm_dir]⟩

def speedRound (hkn : k ≤ n) (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s)
    (h : Regular W z t) (hI : ∀ s ∈ I, Regular W z s) (ha : Frame u.val a) :
    RoundDerivatives ((graph hI).F k) t u where
  e := direction ha
  tangent := ha.normal
  ortho := ha.orth
  dt := Space.dt (Speed.U k W z) t u.val
  grad i := fderiv ℝ (Speed.U k W z t) u.val (a i)
  hess i := fderiv ℝ (fderiv ℝ (Speed.U k W z t)) u.val (a i) (a i)
  time := Speed.graph_time hkn hw h hI u
  spatial i := by
    have he (y) : (graph hI).F k t y = Speed.U k W z t y.val :=
      (Speed.value hkn hw.self_of_nhds h y).symm
    simp only [he]
    exact (Speed.onRays hkn hw.self_of_nhds h).circle u (direction ha i) (ha.normal i)

end ChristoffelMinkowski.Continuation.Radial
