module

public import ChristoffelMinkowski.PathWidths

/-!
# Equation (6.2) on the intervals used in Lemma 6.4

We use the change of coordinates of Lemma 6.1 and the estimate of
Lemma 5.2 on every interval. The local maximum principle and weak
Harnack inequality of Lieberman are applied to the two exponential
multiples of the speed.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Continuation
open Spherical LowerSpeed Evolution Curvature
variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {W₀ : Slice n}
  {P : Bounds} {z : Ambient n} {I : Set ℝ} {s t l L : ℝ}
  {G : Graph W z I} {y : Directions n} {Q : Parameters}

/-- Action of the spatial operator on the speed in this radial chart. -/
def CoordinateChange.spatial (q : CoordinateChange k P G l L t y) :=
  (∑ i, q.A i * q.J.hess i) +
    ∑ j, (q.C j - q.p.A.μ * q.R j - (q.p.A.μ * q.p.A.f - q.p.A.F) * q.N j) * q.J.grad j

theorem CoordinateChange.speed_equation (q : CoordinateChange k P G l L t y)
    (hk : 0 < k) (hkn : k ≤ n) :
    ∃ d₁ d₂ : ℝ, -q.J.dt + q.spatial = -d₁ * G.F k t y - d₂ ∧ 0 ≤ d₁ ∧
      d₁ ≤ (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * (G.F k t y)^2 ∧
      |d₂| ≤ P.M * P.H * d₁ := by
  let p := q.p
  let D := traceSquare p.A
  let R := ∑ i, p.A.dF i * p.A.q i * (p.A.κ i)^2
  have he := p.N.curvature p.C p.variation p.hessian rfl
  unfold Evolution.L at he
  rw [q.gradient] at he
  have he' : (∑ i, p.A.dF i * p.dt i i) = (∑ i, p.A.dF i * p.B i i) -
      (∑ j, p.A.μ * q.R j * q.J.grad j) + D * p.A.F + -(p.A.μ * (D * p.A.f + R)) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    unfold D R
    linarith only [he]
  have hr := Regularity.round_equation q.C q.R q.N q.J.grad q.time q.connection he'
  have hv : G.F k t y = p.A.F := p.value
  rw [hv]
  have hell := elliptic_diagonal hkn p.positive p.linearization
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hell i) (sq_nonneg _)
  refine ⟨D, -(p.A.μ * (D * p.A.f + R)), ?_, hD, ?_, ?_⟩
  · unfold CoordinateChange.spatial
    rw [← add_assoc, eq_sub_iff_add_eq, neg_mul, eq_neg_iff_add_eq_zero]
    linarith only [hr]
  · unfold D
    rw [traceSquare_eq p.linearization, p.speed]
    exact (curvatureSpeed_square_bounds hk hkn p.positive P.eps_pos p.pinching).2
  · rw [abs_neg, abs_of_nonneg
      (mul_nonneg p.multiplier_nonneg (anisotropy_nonneg hell p.anisotropy_nonneg))]
    refine (mul_le_mul p.multiplier_bound (anisotropy_upper hell p.anisotropy)
      (anisotropy_nonneg hell p.anisotropy_nonneg) P.multiplier_nonneg).trans_eq ?_
    unfold D
    ring

/-- Only the linear spatial operator and the local parabolic inequalities
on the given graph enter here. The zero order terms are computed above. -/
structure Lieberman (k : ℕ) (P : Bounds) (Q : Parameters) (G : Graph W z I) (s : ℝ) where
  l : ℝ
  L : ℝ
  elliptic : 0 < l
  A : ℝ → (Directions n → ℝ) →ₗ[ℝ] (Directions n → ℝ)
  cont : ContinuousOn (fun p : ℝ × Directions n => G.F k p.1 p.2)
    (Ico s (s + 2 * Q.ℓ) ×ˢ univ)
  coordinates : ∀ t ∈ Ioo s (s + 2 * Q.ℓ), ∀ y,
    ∃ q : CoordinateChange k P G l L t y, A t (G.F k t) y = q.spatial
  maximum : LocalMaximum (area n) Q s A (weighted (-Q.γ) s (G.F k))
  harnack : WeakHarnack (area n) Q (s + Q.shift) A
    (weighted Q.γ (s + Q.shift) (G.F k))

theorem Lieberman.chart (R : Lieberman k P Q G s) (hk : 0 < k) (hkn : k ≤ n)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hs : 0 ≤ s)
    (hi : Ico s (s + 2 * Q.ℓ) ⊆ I)
    (hu : ∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ Q.U)
    (hK : Q.K = (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)
    (hB : Q.B = P.M * P.H) :
    Nonempty (Chart (area n) Q (speedF k W) s) := by
  refine ⟨G.F k, R.A, ?_, R.cont, ?_, ?_, ?_, ?_, R.maximum, R.harnack⟩
  · intro t ht
    exact (G.onto t (hi ht)).range_comp (speedF k W t) |>.symm
  · intro t ht y
    have h := (hw t (hs.trans ht.1)).radii (G.label t y)
    exact curvatureSpeed_pos k fun i => inv_pos.mp (h.1 i)
  · exact fun t ht y => hu t (hs.trans ht.1) (G.label t y)
  · intro t ht y
    obtain ⟨q, _⟩ := R.coordinates t ht y
    exact q.J.time.differentiableAt
  · intro t ht y
    obtain ⟨q, hq⟩ := R.coordinates t ht y
    rw [L₀, hq, q.J.time.deriv, hK, hB]
    exact q.speed_equation hk hkn

end ChristoffelMinkowski.Continuation
