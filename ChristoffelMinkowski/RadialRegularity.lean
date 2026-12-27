module

public import ChristoffelMinkowski.FiniteEstimates
public import ChristoffelMinkowski.Regularity

/-!
# The scalar equation on a radial chart

We write (6.2) at a point in an orthonormal frame which diagonalizes the
principal part on the round sphere. The derivatives in this frame are
defined by restriction to great circles. The change of coordinates, the
metric bounds and the ellipticity constants are geometric inputs. The
calculation uses (2.1) and the upper bound for the speed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical Curvature Evolution Pinching Regularity

variable {n k : ℕ} {φ : Ambient n → ℝ} {a t T U : ℝ} {W : ℝ → Slice n}
    {P : Bounds} {z : Ambient n} {I : Set ℝ} {y : Directions n}

def mu (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (r : ℝ) :=
  multiplier (area n) k (W r).p (fun u => φ u.val)

/-- A fixed center on a time interval. The ambient extensions of the
radial functions allow all spatial norms to be taken in the same space. -/
structure Graph (W : ℝ → Slice n) (z : Ambient n) (I : Set ℝ) where
  ρ : ℝ → Ambient n → ℝ
  v : ℝ → Directions n → ℝ
  label : ℝ → Directions n → Directions n
  onto : ∀ t ∈ I, Function.Surjective (label t)
  radial : ∀ t ∈ I, ∀ y, (W t).X (label t y) = z + ρ t y.val • y.val
  smooth : ∀ t ∈ I, ∀ y : Directions n, ContDiffAt ℝ ∞ (ρ t) y.val
  positive : ∀ t ∈ I, ∀ y : Directions n, 0 < ρ t y.val
  v_pos : ∀ t ∈ I, ∀ y, 0 < v t y

namespace Graph
variable (G : Graph W z I)

def F (k : ℕ) (r : ℝ) (x : Directions n) := speedF k W r (G.label r x)

def f (k : ℕ) (φ : Ambient n → ℝ) (r : ℝ) (x : Directions n) :=
  φ ((W r).ν (G.label r x)).val ^ (-(1 : ℝ) / k)

def net (k : ℕ) (φ : Ambient n → ℝ) (r : ℝ) (x : Directions n) :=
  mu k φ W r * G.f k φ r x - G.F k r x

def jet (m : ℕ) (r : ℝ) (x : Directions n) := iteratedFDeriv ℝ m (G.ρ r) x.val

def radiiBound (δ D : ℝ) : Prop :=
  ∀ r ∈ I, ∀ u : Directions n, G.ρ r u.val ∈ Icc (2 * δ) D

theorem radii_bound (hw : SolvesOn k φ W 0 T) (g : Geometry k P W T)
    (hi : I ⊆ Ico 0 T) (hz : ∀ r ∈ I, closedBall z (2 * P.δ) ⊆ body (W r)) :
    G.radiiBound P.δ P.D := by
  intro r hr u
  have hp := (mul_pos zero_lt_two P.radius_pos).le
  have hlo := height_lower (hw r (hi hr)) hp (hz r hr) (G.label r u)
  have he : ‖(W r).X (G.label r u) - z‖ = G.ρ r u.val := by
    rw [G.radial r hr, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_eq_abs, abs_of_pos (G.positive r hr u)]
  rw [← he]
  refine ⟨hlo.trans ?_, g.diameter r (hi hr) z (hz r hr (mem_closedBall_self hp)) _⟩
  have h := real_inner_le_norm ((W r).X (G.label r u) - z) ((W r).ν (G.label r u)).val
  rwa [norm_eq_of_mem_sphere, mul_one] at h

/-- Equation (6.1), at the current radial label. -/
def Evolves (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y : Directions n, HasDerivAt (fun r => G.ρ r y.val)
    (G.net k φ t y * G.v t y) t

theorem frozen (he : G.Evolves k φ) (ht : t ∈ I) (y : Directions n) :
    G.F k t y = mu k φ W t * G.f k φ t y - deriv (fun r => G.ρ r y.val) t / G.v t y := by
  exact elliptic_equation (G.v_pos t ht y) (he t ht y).deriv

end Graph

/-- Hölder seminorms on a cylinder, including the case of a time
interval with an excluded upper endpoint. -/
def Spatial {E : Type*} [PseudoMetricSpace E] (I : Set ℝ) (α B : ℝ)
    (u : ℝ → Directions n → E) : Prop :=
  ∀ t ∈ I, ∀ x y, dist (u t x) (u t y) ≤ B * dist x y ^ α

def Temporal {E : Type*} [PseudoMetricSpace E] (I : Set ℝ) (β B : ℝ)
    (u : ℝ → Directions n → E) : Prop :=
  ∀ t ∈ I, ∀ r ∈ I, ∀ x, dist (u t x) (u r x) ≤ B * |t - r| ^ β

def Parabolic {E : Type*} [PseudoMetricSpace E] (I : Set ℝ) (α B : ℝ)
    (u : ℝ → Directions n → E) : Prop :=
  Spatial I α B u ∧ Temporal I (α / 2) B u

/-- The diagonal spatial derivatives of a scalar function on the cylinder. -/
structure RoundDerivatives (u : ℝ → Directions n → ℝ) (t : ℝ) (y : Directions n) where
  e : Fin n → Directions n
  tangent : ∀ i, ⟪y.val, (e i).val⟫ = 0
  ortho : ∀ i j, ⟪(e i).val, (e j).val⟫ = if i = j then 1 else 0
  dt : ℝ
  grad : Fin n → ℝ
  hess : Fin n → ℝ
  time : HasDerivAt (fun r => u r y) dt t
  spatial : ∀ i, ∃ d : ℝ → ℝ, d 0 = grad i ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt
      (fun s => u t (Homotopy.circle y (e i) (tangent i) s)) (d r) r) ∧
    HasDerivAt d (hess i) 0

/-- The uniform parabolic inequalities needed for the local estimate of
Lieberman. The constant term is allowed to have either sign. -/
def LinearEquation (I : Set ℝ) (l L B D : ℝ) (u : ℝ → Directions n → ℝ) : Prop :=
  ∀ t ∈ I, ∀ y, ∃ (J : RoundDerivatives u t y) (a b : Fin n → ℝ) (d₁ d₂ : ℝ),
    (∀ i, a i ∈ Icc l L) ∧ (∀ i, |b i| ≤ B) ∧ d₁ ∈ Icc 0 D ∧
    -J.dt + (∑ i, a i * J.hess i) + (∑ i, b i * J.grad i) + d₁ * u t y + d₂ = 0 ∧
    |d₂| ≤ D

variable {G : Graph W z I} {l L : ℝ}

/-- The coordinate identities before substitution of (2.1). A is the
principal part, C the contracted difference of the connections, R the
raised derivative of the anisotropy, and N the angular velocity per unit
normal speed. -/
structure CoordinateChange (k : ℕ) (P : Bounds) (G : Graph W z I) (l L : ℝ)
    (t : ℝ) (y : Directions n) where
  p : PointData k P W t (G.label t y)
  J : RoundDerivatives (G.F k) t y
  A : Fin n → ℝ
  C : Fin n → ℝ
  R : Fin n → ℝ
  N : Fin n → ℝ
  elliptic : ∀ i, A i ∈ Icc l L
  bounds : ∀ i, |C i| ≤ L ∧ |R i| ≤ L ∧ |N i| ≤ L
  f_bound : p.A.f ≤ L
  time : (∑ i, p.A.dF i * p.dt i i) = J.dt +
    ∑ j, (p.A.μ * p.A.f - p.A.F) * N j * J.grad j
  connection : (∑ i, p.A.dF i * p.B i i) =
    (∑ i, A i * J.hess i) + ∑ j, C j * J.grad j
  gradient : (∑ j, gradF p.A j * p.N.grad j) = ∑ j, R j * J.grad j

def driftBound (P : Bounds) (U L : ℝ) :=
  L + P.M * L + (P.M * L + U) * L

def zeroBound (P : Bounds) (n k : ℕ) (U : ℝ) :=
  (1 + P.M * P.H) * ((P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * U^2)

/-- The linear equation on the times for which the change of coordinates
is differentiable. At the initial time the underlying solution can have
an arbitrary extension of its normal and principal curvatures to the left. -/
theorem round_linear_on {J : Set ℝ} (hk : 0 < k) (hkn : k ≤ n)
    (hu : ∀ t ∈ J, ∀ y, G.F k t y ≤ U)
    (h : ∀ t ∈ J, ∀ y, Nonempty (CoordinateChange k P G l L t y)) :
    LinearEquation J l L (driftBound P U L) (zeroBound P n k U) (G.F k) := by
  intro t ht y
  obtain ⟨q⟩ := h t ht y
  let p := q.p
  let D := traceSquare p.A
  let Q := ∑ i, p.A.dF i * p.A.q i * (p.A.κ i)^2
  let b := fun i => q.C i - p.A.μ * q.R i - (p.A.μ * p.A.f - p.A.F) * q.N i
  have hp : 0 < p.A.F := p.speed.symm ▸ curvatureSpeed_pos k p.positive
  have hfu : p.A.F ≤ U := p.value ▸ hu t ht y
  have hell := elliptic_diagonal hkn p.positive p.linearization
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => mul_nonneg (hell i) (sq_nonneg _)
  let Z := (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹ * U^2
  have hZ : D ≤ Z := by
    have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    unfold D Z
    rw [traceSquare_eq p.linearization]
    apply (curvatureSpeed_square_bounds hk hkn p.positive P.eps_pos p.pinching).2.trans
    rw [← p.speed]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hfu 2)
      (inv_pos.mpr (mul_pos P.eps_pos (Real.rpow_pos_of_pos hc _))).le
  have hM := P.multiplier_nonneg
  have hH := P.hess_nonneg
  refine ⟨q.J, q.A, b, D, -(p.A.μ * (D * p.A.f + Q)), q.elliptic, ?_, ?_, ?_, ?_⟩
  · intro i
    have he : |p.A.μ * p.A.f - p.A.F| ≤ P.M * L + U := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg (mul_nonneg p.multiplier_nonneg p.f_nonneg)]
        exact mul_le_mul p.multiplier_bound q.f_bound p.f_nonneg hM
      · rwa [abs_of_pos hp]
    have hR : |p.A.μ * q.R i| ≤ P.M * L := by
      rw [abs_mul, abs_of_nonneg p.multiplier_nonneg]
      exact mul_le_mul p.multiplier_bound (q.bounds i).2.1 (abs_nonneg _) hM
    unfold b driftBound
    refine (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (q.bounds i).1 hR)) ?_)
    rw [abs_mul]
    exact mul_le_mul he (q.bounds i).2.2 (abs_nonneg _) ((abs_nonneg _).trans he)
  · refine ⟨hD, hZ.trans ?_⟩
    exact le_mul_of_one_le_left (hD.trans hZ) (le_add_of_nonneg_right (mul_nonneg hM hH))
  · have he := p.N.curvature p.C p.variation p.hessian rfl
    unfold Evolution.L at he
    rw [q.gradient] at he
    have he' : (∑ i, p.A.dF i * p.dt i i) = (∑ i, p.A.dF i * p.B i i) -
        (∑ j, p.A.μ * q.R j * q.J.grad j) + D * p.A.F + -(p.A.μ * (D * p.A.f + Q)) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      unfold D Q
      linarith only [he]
    have hval : G.F k t y = p.A.F := p.value
    rw [hval]
    exact round_equation q.C q.R q.N q.J.grad q.time q.connection he'
  · rw [abs_neg, abs_of_nonneg
      (mul_nonneg p.multiplier_nonneg (anisotropy_nonneg hell p.anisotropy_nonneg))]
    refine (mul_le_mul p.multiplier_bound (anisotropy_upper hell p.anisotropy)
      (anisotropy_nonneg hell p.anisotropy_nonneg) hM).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hZ hD
      (add_nonneg zero_le_one (mul_nonneg hM hH))

theorem round_linear (hk : 0 < k) (hkn : k ≤ n)
    (hu : ∀ t ∈ I, ∀ y, G.F k t y ≤ U)
    (h : ∀ t ∈ I, ∀ y, Nonempty (CoordinateChange k P G l L t y)) :
    LinearEquation I l L (driftBound P U L) (zeroBound P n k U) (G.F k) :=
  round_linear_on hk hkn hu h

/-- The Hölder estimate on the round sphere, conditional on Lieberman's
linear estimate for (6.2) with the indicated coefficient bounds. -/
theorem speed_holder {α B : ℝ} (hk : 0 < k) (hkn : k ≤ n)
    (hu : ∀ t ∈ I, ∀ y, G.F k t y ≤ U)
    (h : ∀ t ∈ I, ∀ y, Nonempty (CoordinateChange k P G l L t y))
    (hlie : LinearEquation I l L (driftBound P U L) (zeroBound P n k U) (G.F k) →
      Parabolic I α B (G.F k)) : Parabolic I α B (G.F k) :=
  hlie (round_linear hk hkn hu h)

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev ChartMap (n : ℕ) := Directions n → (Fin n → ℝ) → Directions n

def rankOne (q : Fin n → ℝ) : Mat n := fun i j => q i * q j

def direction (i : Fin n) : Fin n → ℝ := Pi.single i 1

def shifted (χ : ChartMap n) (y : Directions n) (i : Fin n) (τ : ℝ) :=
  χ y (τ • direction i)

def quotientHessian (G : Graph W z I) (χ : ChartMap n) (t : ℝ) (y : Directions n)
    (i : Fin n) (τ : ℝ) : Mat n :=
  let w := fun u : Fin n → ℝ =>
    (G.ρ t (χ y (u + τ • direction i)).val - G.ρ t (χ y u).val) / τ
  fun j l => iteratedFDeriv ℝ 2 w 0 ![direction j, direction l]

/-- Geometric inputs for the difference quotients on page 2388. The map
R is the remainder in the difference of the shape operators. The linear
map A contracts the Hessian with the inverse metric divided by vρ². -/
structure Segment (G : Graph W z I) (k : ℕ) (φ : Ambient n → ℝ)
    (χ : ChartMap n) (l L B : ℝ) (t : ℝ) (y : Directions n) (i : Fin n) (τ : ℝ) where
  a : Mat n
  b : Mat n
  speed : Mat n → ℝ
  V : ℝ → ℝ
  dV : ℝ → ℝ
  D : ℝ → Mat n →L[ℝ] ℝ
  A : Mat n →L[ℝ] Mat n
  R : Mat n
  data : SegmentData speed a b V dV D τ
  left_speed : speed a = G.F k t y
  right_speed : speed b = G.F k t (shifted χ y i τ)
  scale : ∀ s ∈ Set.uIcc (0 : ℝ) 1, V s = G.v t (shifted χ y i (s * τ))
  decomposition : τ⁻¹ • (b - a) = R - A (quotientHessian G χ t y i τ)
  elliptic : ∀ q : Fin n → ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
    V s * D s (A (rankOne q)) ∈ Icc (l * ∑ j, q j ^ 2) (L * ∑ j, q j ^ 2)
  forcing : |mu k φ W t * ((G.f k φ t (shifted χ y i τ) * V 1 - G.f k φ t y * V 0) / τ)
    - (∫ s in (0 : ℝ)..1, dV s * speed (segment a b s)) - coefficient V D R| ≤ B

def DifferenceEquation (G : Graph W z I) (χ : ChartMap n) (l L B h : ℝ) : Prop :=
  ∀ t ∈ I, ∀ y i τ, 0 < |τ| → |τ| < h → ∃ (A : Mat n →L[ℝ] ℝ) (b : ℝ),
    (∀ q : Fin n → ℝ, A (rankOne q) ∈ Icc (l * ∑ j, q j ^ 2) (L * ∑ j, q j ^ 2)) ∧
    |b| ≤ B ∧ HasDerivAt
      (fun r => (G.ρ r (shifted χ y i τ).val - G.ρ r y.val) / τ)
      (A (quotientHessian G χ t y i τ) + b) t

theorem differences {χ : ChartMap n} {B h : ℝ} (he : G.Evolves k φ)
    (hχ : ∀ y, χ y 0 = y)
    (hs : ∀ t ∈ I, ∀ y i τ, 0 < |τ| → |τ| < h →
      Nonempty (Segment G k φ χ l L B t y i τ)) : DifferenceEquation G χ l L B h := by
  intro t ht y i τ hτ hτ'
  obtain ⟨q⟩ := hs t ht y i τ hτ hτ'
  refine ⟨(coefficient q.V q.D).comp q.A, _, ?_, q.forcing, ?_⟩
  · intro w
    have hc : ContinuousOn q.V (uIcc 0 1) :=
      fun s hs' => (q.data.velocity s hs').continuousAt.continuousWithinAt
    exact coefficient_bounds hc q.data.continuous_L (q.elliptic w)
  · have h₀ : q.V 0 = G.v t y := by
      simpa [shifted, hχ] using q.scale 0 left_mem_uIcc
    have h₁ : q.V 1 = G.v t (shifted χ y i τ) := by
      simpa using q.scale 1 right_mem_uIcc
    exact difference_equation q.data (abs_pos.mp hτ)
      (ρ₀ := fun r => G.ρ r y.val) (ρ₁ := fun r => G.ρ r (shifted χ y i τ).val)
      (by rw [q.left_speed, h₀]; exact he t ht y)
      (by rw [q.right_speed, h₁]; exact he t ht _) q.decomposition

end ChristoffelMinkowski.Continuation
