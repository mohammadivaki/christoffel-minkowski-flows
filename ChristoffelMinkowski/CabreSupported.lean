module

public import ChristoffelMinkowski.CabrePlane

/-!
# The hypotheses of the interior estimate for the radial graph

The speed is decreasing in the Hessian of ρ. We apply the estimate
to −ρ. The radial second derivative at q in the direction of p
contributes a Lipschitz error.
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


variable {A J : ℝ}

theorem symbol_at (hB : Bounds n k P.ε l L) (g : Geometry k φ P W z t)
    (ha : Newton.Frame y.val a) (hp : p ∈ patch y) :
    ∃ B : M (n+1), Coefficients (lam P l) (max (lam P l) (Lam P L)) 0 B 0 ∧
      ∀ q : Ambient n,
      fderiv ℝ (matrixSpeed k) (shape W z t y a p)
        (frozen W z t y a p (Hess W z t q) - shape W z t y a p) =
      contract B (hessianMatrix (-(radius W z t)) q) -
        contract B (hessianMatrix (-(radius W z t)) p) +
        Hess W z t q (directionOf p).val (directionOf p).val := by
  have hc : factor W z t p ∈ Icc (cosine P / 4 / P.D^2) (4 / (2 * P.δ)^2) :=
    factor_bounds ⟨g.cosine_bound _,angle_le _ _ _ _⟩ (sizes hp) (g.radii _)
  obtain ⟨B,h₀,h₁⟩ := symbol hB (admissible g ha hp).1 (norm_eq_of_mem_sphere _)
    (g.cosine_bound _) (axes_frame g ha hp) hc
  refine ⟨B,h₀,fun q => ?_⟩
  rw [contract_neg,contract_neg,h₁,h₁,frozen_sub g,map_smul,smul_eq_mul,map_sub]
  have hh := hess_radial g.regular hp
  unfold Hess at *
  linarith only [hh]

theorem speed_bound (hp : p ∈ patch y) (q : Ambient n)
    (hf : ∀ u v, dist (speedF k W t (label W z t u)) (speedF k W t (label W z t v))
      ≤ H * dist u v ^ β) (hH : 0 ≤ H) (hβ : 0 < β) :
    speedF k W t (label W z t (directionOf p)) - speedF k W t (label W z t (directionOf q)) ≤
      H * 4^β * dist p q ^ β := by
  have hh := hf (directionOf p) (directionOf q)
  rw [Real.dist_eq] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (directions hp q) hβ.le) hH)
  rw [Real.mul_rpow (by norm_num) dist_nonneg,← mul_assoc] at he
  exact (le_abs_self _).trans he

def modulus (n : ℕ) (L A J H β C : ℝ) :=
  H * 4^β + (coefficient n L A J + 32 * C)

theorem modulus_nonneg (n : ℕ) (hL : 0 < L) (hA : 0 ≤ A) (hH : 0 ≤ H) (hC : 0 ≤ C) :
    0 ≤ modulus n L A J H β C :=
  add_nonneg (by positivity) (add_nonneg (coefficient_nonneg n hL hA) (by positivity))

theorem supported (hk : 0 < k) (hkn : k ≤ n) (hB : Bounds n k P.ε l L)
    (g : Geometry k φ P W z t) (ha : Newton.Frame y.val a)
    (hC : 0 ≤ C) (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (hJ : 0 ≤ J) (hs : coordsBound W z t J)
    (hA : 0 ≤ A) (he : Evaluation n P C A)
    (hf : ∀ u v, dist (speedF k W t (label W z t u)) (speedF k W t (label W z t v))
      ≤ H * dist u v ^ β) (hH : 0 ≤ H) (hβ : β ∈ Ioo (0:ℝ) 1) :
    Cabre.Supported (patch y) (lam P l) (max (lam P l) (Lam P L))
      (modulus n L A J H β C) β (-(radius W z t)) := by
  refine ⟨fun p hp => ((regular_rays g.regular).smooth p (ne hp)).neg,fun p hp => ?_⟩
  obtain ⟨B,h₀,h₁⟩ := symbol_at hB g ha hp
  refine ⟨B,h₀,fun q hq => ?_⟩
  have h₂ := plane hk hkn hB g ha hp hq hj hJ hs hA he
  rw [h₁] at h₂
  have h₃ := speed_bound hp q hf hH hβ.1
  have h₄ := (abs_le.mp (radial_bound g.regular hp hq hj)).2
  have h₅ : dist p q ≤ dist p q ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
      dist_nonneg (small_dist hp hq) hβ.1.le hβ.2.le
  have h₆ := mul_le_mul_of_nonneg_left h₅ (add_nonneg
    (coefficient_nonneg (J := J) n hB.upper hA) (by positivity : 0 ≤ 32*C))
  unfold modulus
  linarith only [h₂,h₃,h₄,h₆]

theorem second_neg (f : Ambient n → ℝ) (p : Ambient n) :
    fderiv ℝ (fderiv ℝ (-f)) p = -fderiv ℝ (fderiv ℝ f) p := by
  have he : fderiv ℝ (-f) = -fderiv ℝ f := funext fun _ => fderiv_neg
  rw [he,fderiv_neg]

theorem bounded (g : Geometry k φ P W z t)
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C) (y : Directions n) :
    Cabre.Bounded (patch y) (4*C) (-(radius W z t)) := by
  apply Cabre.bounded_of_norm
  intro p hp
  rw [second_neg]
  exact (norm_neg (Hess W z t p)).trans_le (hess_bound g.regular hp hj)

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
