module

public import ChristoffelMinkowski.CabreShape

/-!
# The Bellman supporting inequality on a patch

At p we evaluate the supporting plane on the Hessian at q.
The first derivatives and the length of the ray are frozen at p.
The error is bounded by the Lipschitz constant of the evaluation
and the uniform norm bound on the derivative of the speed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular

open Spherical Pinching TauCeti.PDE ChristoffelMinkowski.Parabolic
open RadialSlice FirstOrder

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {u y : Directions n} {p q v X N : Ambient n} {P : Continuation.Bounds}
    {a b : Fin n → Ambient n} {I : Set ℝ} {l L U B C K H β : ℝ}


variable {A J : ℝ} {Q : Form n}

theorem input_mem (ha : Newton.Frame y.val a) (hp : p ∈ patch y)
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (hQ : ‖Q‖ ≤ 4*C) : input W z t y a p Q ∈ domain n P C := by
  refine ⟨⟨⟨y.prop,?_⟩,⟨(hj _).1,sizes hp⟩,?_⟩,near hp⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (ha.norm_dir j).le
  · rw [mem_closedBall,dist_zero_right (E := Form n)]
    exact hQ

theorem input_dist (hp : p ∈ patch y) (hJ : 0 ≤ J) (hs : coordsBound W z t J)
    (a : Fin n → Ambient n) (q : Ambient n) (Q : Form n) :
    dist (input W z t y a q Q) (input W z t y a p Q) ≤ max 1 (J*4) * dist p q := by
  have hh : dist p q ≤ max 1 (J*4) * dist p q :=
    le_mul_of_one_le_left dist_nonneg (le_max_left _ _)
  have hz := dist_nonneg.trans hh
  dsimp only [input]
  rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_self,Prod.dist_eq]
  refine max_le hz (max_le (max_le ?_ ?_) hz)
  · rw [dist_comm]
    exact (hs _ _).trans ((mul_le_mul_of_nonneg_left (directions hp _) hJ).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  · rw [dist_comm]
    exact (dist_norm_norm_le p q).trans (by rw [← dist_eq_norm]; exact hh)

def coefficient (n : ℕ) (L A J : ℝ) := normBound n L * (A * max 1 (J*4))

theorem coefficient_nonneg (n : ℕ) (hL : 0 < L) (hA : 0 ≤ A) : 0 ≤ coefficient n L A J := by
  unfold coefficient normBound
  positivity

theorem plane (hk : 0 < k) (hkn : k ≤ n) (hB : Bounds n k P.ε l L)
    (g : Geometry k φ P W z t) (ha : Newton.Frame y.val a)
    (hp : p ∈ patch y) (hq : q ∈ patch y)
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (hJ : 0 ≤ J) (hs : coordsBound W z t J)
    (hA : 0 ≤ A) (he : Evaluation n P C A) :
    speedF k W t (label W z t (directionOf q)) ≤ speedF k W t (label W z t (directionOf p)) +
      fderiv ℝ (matrixSpeed k) (shape W z t y a p)
        (frozen W z t y a p (Hess W z t q) - shape W z t y a p) +
      coefficient n L A J * dist p q := by
  have h₀ := hess_bound g.regular hq hj
  have h₁ := (he _ (input_mem ha hq hj h₀) _ (input_mem ha hp hj h₀)).trans
    (mul_le_mul_of_nonneg_left (input_dist hp hJ hs a q _) hA)
  change dist (shape W z t y a q) (frozen W z t y a p (Hess W z t q)) ≤ _ at h₁
  rw [dist_eq_norm,← mul_assoc] at h₁
  obtain ⟨h₂,h₂'⟩ := admissible g ha hp
  obtain ⟨h₃,h₃'⟩ := admissible g ha hq
  have h₄ := supporting hk hkn h₂ h₃
  have h₅ := euler hk hkn h₂
  have hn : 0 ≤ normBound n L := by have := hB.upper; unfold normBound; positivity
  have h₆ := (abs_le.mp (hB.derivative h₂ _)).2.trans (mul_le_mul_of_nonneg_left h₁ hn)
  rw [map_sub] at h₆
  rw [map_sub,coefficient]
  linarith only [h₂',h₃',h₄,h₅,h₆]

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
