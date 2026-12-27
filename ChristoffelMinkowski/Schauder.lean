module

public import ChristoffelMinkowski.IntegralCoordinates
public import ChristoffelMinkowski.Bellman
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularity in the radial coordinates of Section 6

The linear parabolic estimate is applied to F. We use its spatial
regularity in the elliptic equation at a fixed time. The estimates for
the difference quotients concern the time dependence of the first and
second derivatives. To treat the nonlocal term, we use the variation of
the two integrals in the multiplier. No time derivative of the multiplier
is assumed.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
namespace ChristoffelMinkowski.Continuation
open Spherical Regularity

variable {n k : ℕ} {φ : Ambient n → ℝ} {a t T U α B C L M : ℝ} {W : ℝ → Slice n}
    {P : Bounds} {z : Ambient n} {I : Set ℝ} {G : Graph W z I}

/-- The Hölder estimate on the multiplier follows from the corresponding
two estimates on integrals and a positive lower bound on the denominator. -/
theorem mu_holder {d : ℝ} (hd : 0 < d) (hB : 0 ≤ B)
    (hD : ∀ t ∈ I, d ≤ denominator k φ W t) (hm : ∀ t ∈ I, |mu k φ W t| ≤ M)
    (h : ∀ t ∈ I, ∀ r ∈ I,
      |numerator k W t - numerator k W r| ≤ B * |t - r| ^ (α / 2) ∧
      |denominator k φ W t - denominator k φ W r| ≤ B * |t - r| ^ (α / 2)) :
    Parabolic I α ((B + M * B) / d) (fun t (_ : Directions n) => mu k φ W t) := by
  have he (t : ℝ) (ht : t ∈ I) : mu k φ W t * denominator k φ W t = numerator k W t :=
    div_mul_cancel₀ _ (hd.trans_le (hD t ht)).ne'
  constructor
  · intro t ht x y
    rw [dist_self]
    exact mul_nonneg (div_nonneg (add_nonneg hB
      (mul_nonneg ((abs_nonneg _).trans (hm t ht)) hB)) hd.le) (Real.rpow_nonneg dist_nonneg _)
  · intro t ht r hr x
    rw [Real.dist_eq, div_mul_eq_mul_div, le_div_iff₀ hd]
    have hh := h t ht r hr
    calc
      _ ≤ |mu k φ W t - mu k φ W r| * denominator k φ W t :=
        mul_le_mul_of_nonneg_left (hD t ht) (abs_nonneg _)
      _ = |(numerator k W t - numerator k W r) -
          mu k φ W r * (denominator k φ W t - denominator k φ W r)| := by
        rw [← abs_of_pos (hd.trans_le (hD t ht)), ← abs_mul, abs_of_pos (hd.trans_le (hD t ht)),
          ← he t ht, ← he r hr]
        congr 1
        ring
      _ ≤ B * |t - r| ^ (α / 2) + M * (B * |t - r| ^ (α / 2)) := by
        refine (abs_sub _ _).trans (add_le_add hh.1 ?_)
        rw [abs_mul]
        exact mul_le_mul (hm r hr) hh.2 (abs_nonneg _) ((abs_nonneg _).trans (hm r hr))
      _ = _ := by ring

variable {u v : ℝ → Directions n → ℝ}

theorem Parabolic.sub (hu : Parabolic I α B u) (hv : Parabolic I α C v) :
    Parabolic I α (B+C) (fun t x => u t x - v t x) := by
  constructor
  · intro t ht x y
    rw [add_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (hu.1 t ht x y) (hv.1 t ht x y))
  · intro t ht r hr x
    rw [add_mul]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (hu.2 t ht r hr x) (hv.2 t ht r hr x))

private theorem product_dist {a b c d r : ℝ} (ha : |a| ≤ L) (hd : |d| ≤ M)
    (hac : dist a c ≤ B * r) (hbd : dist b d ≤ C * r) :
    dist (a*b) (c*d) ≤ (L*C + M*B) * r := by
  rw [Real.dist_eq, show a*b-c*d = a*(b-d)+d*(a-c) by ring]
  rw [Real.dist_eq] at hac hbd
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hd hac (abs_nonneg _) ((abs_nonneg _).trans hd))

theorem Parabolic.mul (hu : Parabolic I α B u) (hv : Parabolic I α C v)
    (h₁ : ∀ t ∈ I, ∀ x, |u t x| ≤ L) (h₂ : ∀ t ∈ I, ∀ x, |v t x| ≤ M) :
    Parabolic I α (L*C + M*B) (fun t x => u t x * v t x) := by
  exact ⟨fun t ht x y => product_dist (h₁ t ht x) (h₂ t ht y) (hu.1 t ht x y) (hv.1 t ht x y),
    fun t ht r hr x => product_dist (h₁ t ht x) (h₂ r hr x) (hu.2 t ht r hr x) (hv.2 t ht r hr x)⟩

def JetBounds (G : Graph W z I) (m : ℕ) : Prop :=
  ∀ j ≤ m, ∃ B : ℝ, ∀ t ∈ I, ∀ y, ‖G.jet j t y‖ ≤ B

def SpatialHessian (G : Graph W z I) (χ : ChartMap n) (t : ℝ) (y : Directions n) : Mat n :=
  let w := fun u : Fin n → ℝ => G.ρ t (χ y u).val
  fun i j => iteratedFDeriv ℝ 2 w 0 ![direction i, direction j]

/-- The regularity inputs on one fixed graph. The bounds are uniform on
the half-open interval. We use the linear equation at positive times
and the Hölder estimate up to the initial time. Only the Schauder step
uses the compact curvature range. It increases the order by one. -/
structure ChartEstimates (k : ℕ) (φ : Ambient n → ℝ) (P : Bounds) (U : ℝ)
    (G : Graph W z I) where
  α : ℝ
  l : ℝ
  L : ℝ
  B : ℝ
  h : ℝ
  exponent : α ∈ Ioo (0 : ℝ) 1
  ellipticity : 0 < l
  bound_pos : 0 < B
  step : 0 < h
  χ : ChartMap n
  base : ∀ y, χ y 0 = y
  speed_holder : Parabolic I α B (G.F k)
  planes : ℝ → Planes n l L
  admissible : ∀ t ∈ I, ∀ y, SpatialHessian G χ t y ∈ (planes t).admissible y
  curvature : ∀ t ∈ I, ∀ y, (planes t).value y (SpatialHessian G χ t y) = G.F k t y
  cabre : JetBounds G 2 → ∀ t ∈ I, ∀ ψ : Directions n → ℝ,
    (∀ y, (planes t).bellman.op y (SpatialHessian G χ t y) = ψ y) →
    (∀ x y, dist (ψ x) (ψ y) ≤ B * dist x y ^ α) →
    ∀ x y, dist (G.jet 2 t x) (G.jet 2 t y) ≤ B * dist x y ^ α
  segments : JetBounds G 2 → ∀ t ∈ I, ∀ y i τ, 0 < |τ| → |τ| < h →
    Nonempty (Segment G k φ χ l L B t y i τ)
  andrews : JetBounds G 2 → Spatial I α B (G.jet 2) → DifferenceEquation G χ l L B h →
    Temporal I ((1+α)/2) B (G.jet 1) ∧ Temporal I (α/2) B (G.jet 2)
  schauder : ∀ K : Set (Fin n → ℝ), IsCompact K → (∀ v ∈ K, ∀ i, 0 < v i) →
    (∀ t ∈ I, ∀ y, (W t).κ y ∈ K) →
    Spatial I α B (G.jet 2) → Temporal I ((1+α)/2) B (G.jet 1) →
    Temporal I (α/2) B (G.jet 2) →
    (∃ C, Parabolic I α C (fun t y => deriv (fun r => G.ρ r y.val) t)) →
    Temporal I (α/2) B (fun t (y : Directions n) => G.ρ t y.val) →
    (∃ M, Temporal I (α/2) M (fun t (_ : Directions n) => mu k φ W t)) →
    ∀ m : ℕ, 2 ≤ m → JetBounds G m → ∃ D : ℝ, ∀ t ∈ I, ∀ y, ‖G.jet (m+1) t y‖ ≤ D

/-- The chart estimates together with the geometric bounds proved
from the interior ball, pinching and the upper bound for the speed. -/
structure Estimates (k : ℕ) (φ : Ambient n → ℝ) (P : Bounds) (U : ℝ)
    (G : Graph W z I) extends ChartEstimates k φ P U G where
  evolution : G.Evolves k φ
  second : G.radiiBound P.δ P.D → (∀ t ∈ I, ∀ y, G.F k t y ≤ U) → JetBounds G 2
  bounded : ∀ t ∈ I, ∀ y, |G.f k φ t y| ≤ B ∧ |G.v t y| ≤ B
  multiplier : ∀ t ∈ I, |mu k φ W t| ≤ P.M
  integration : IntegralCoordinates k φ G B
  lower_order : Temporal I ((1+α)/2) B (G.jet 1) →
    Parabolic I α B (G.f k φ) ∧ Parabolic I α B G.v

namespace Estimates
variable (E : Estimates k φ P U G) (hk : 0 < k) (hkn : k ≤ n)
    (hr : G.radiiBound P.δ P.D) (hu : ∀ t ∈ I, ∀ y, G.F k t y ≤ U)
/-- The support radii determine the sign of the curvature speed even
at time zero, where no time derivative of the normal is needed. -/
theorem speed_pos (E : Estimates k φ P U G) (t : ℝ) (ht : t ∈ I) (y : Directions n) : 0 < G.F k t y := by
  have hp := ((E.integration.solves t ht).radii (G.label t y)).1
  exact curvatureSpeed_pos k fun i => inv_pos.mp (hp i)

include E hu in
theorem net_bound (t : ℝ) (ht : t ∈ I) (y : Directions n) :
    |G.net k φ t y| ≤ P.M * E.B + U := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (E.multiplier t ht) (E.bounded t ht y).1 (abs_nonneg _) P.multiplier_nonneg
  · rw [abs_of_pos (E.speed_pos t ht y)]
    exact hu t ht y

include E hr hu

/-- The spatial estimate at frozen time and the two time estimates in Lemma 6.2. -/
theorem derivatives :
    Parabolic I E.α E.B (G.F k) ∧ Spatial I E.α E.B (G.jet 2) ∧
    Temporal I ((1+E.α)/2) E.B (G.jet 1) ∧ Temporal I (E.α/2) E.B (G.jet 2) := by
  have hj := E.second hr hu
  have hf := E.speed_holder
  have hs : Spatial I E.α E.B (G.jet 2) := by
    intro t ht
    let ψ := fun y : Directions n =>
      mu k φ W t * G.f k φ t y - deriv (fun r => G.ρ r y.val) t / G.v t y
    have he : G.F k t = ψ := funext (G.frozen E.evolution ht)
    refine E.cabre hj t ht ψ (fun y => ?_) ?_
    · exact ((E.planes t).agrees y _ (E.admissible t ht y)).trans
        ((E.curvature t ht y).trans (congrFun he y))
    rw [← he]
    exact hf.1 t ht
  exact ⟨hf, hs, E.andrews hj hs (differences E.evolution E.base (E.segments hj))⟩

include hk hkn

theorem multiplier_time :
    Parabolic I E.α ((integralBound n E.B + P.M * integralBound n E.B) /
      massBound n k φ E.B) (fun t (_ : Directions n) => mu k φ W t) := by
  obtain ⟨hf, _, h₁, h₂⟩ := E.derivatives hr hu
  have hp := (E.lower_order h₁).1
  exact mu_holder (E.integration.mass_pos E.bound_pos) (integralBound_nonneg n E.bound_pos.le)
    (E.integration.mass_lower hk hkn)
    E.multiplier (E.integration.variations hk hkn E.exponent.1 E.bound_pos.le hf hp
      (fun t ht u => (E.bounded t ht u).1)
      (E.integration.radial_time E.evolution E.exponent E.bound_pos.le) h₁ h₂)

/-- The net speed in Lemma 6.1. We first estimate F, use the time estimates
on the jets to control the multiplier and then subtract the two terms. -/
theorem lemma_6_1 :
    Parabolic I E.α E.B (G.F k) ∧ ∃ C, Parabolic I E.α C (G.net k φ) := by
  obtain ⟨hf, _, h₁, h₂⟩ := E.derivatives hr hu
  have hp := (E.lower_order h₁).1
  have hm := E.multiplier_time hk hkn hr hu
  exact ⟨hf, _, (hm.mul hp (fun t ht _ => E.multiplier t ht)
    (fun t ht y => (E.bounded t ht y).1)).sub hf⟩

theorem lemma_6_2 :
    Spatial I E.α E.B (G.jet 2) ∧ Temporal I ((1+E.α)/2) E.B (G.jet 1) ∧
    Temporal I (E.α/2) E.B (G.jet 2) ∧
    ∃ C, Parabolic I E.α C (fun t y => deriv (fun r => G.ρ r y.val) t) := by
  obtain ⟨_, hs, h₁, h₂⟩ := E.derivatives hr hu
  obtain ⟨_, C, hnet⟩ := E.lemma_6_1 hk hkn hr hu
  have hv := (E.lower_order h₁).2
  have h := hnet.mul hv (E.net_bound hu) (fun t ht y => (E.bounded t ht y).2)
  refine ⟨hs, h₁, h₂, (P.M * E.B + U) * E.B + E.B * C, ?_, ?_⟩
  · intro t ht x y
    simp only [(E.evolution t ht x).deriv, (E.evolution t ht y).deriv]
    exact h.1 t ht x y
  · intro t ht r hr' x
    simp only [(E.evolution t ht x).deriv, (E.evolution r hr' x).deriv]
    exact h.2 t ht r hr' x

theorem bootstrap {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hpos : ∀ v ∈ K, ∀ i, 0 < v i) (hmem : ∀ t ∈ I, ∀ y, (W t).κ y ∈ K) :
    ∃ D : ℕ → ℝ, ∀ m, ∀ t ∈ I, ∀ y, ‖G.jet m t y‖ ≤ D m := by
  obtain ⟨hs, h₁, h₂, ht⟩ := E.lemma_6_2 hk hkn hr hu
  have hstep := E.schauder K hK hpos hmem hs h₁ h₂ ht
    (E.integration.radial_time E.evolution E.exponent E.bound_pos.le)
    ⟨_,(E.multiplier_time hk hkn hr hu).2⟩
  have hall (m : ℕ) : JetBounds G m := by
    induction m with
    | zero => exact fun j hj => E.second hr hu j (by omega)
    | succ m ih =>
      intro j hj
      by_cases h : j ≤ 2
      · exact E.second hr hu j h
      by_cases h' : j ≤ m
      · exact ih j h'
      have he : j = m+1 := by omega
      subst j
      exact hstep m (by omega) ih
  choose D hD using (fun m => hall m m le_rfl)
  exact ⟨D, hD⟩

end Estimates
end ChristoffelMinkowski.Continuation
