module

public import ChristoffelMinkowski.RadialRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two integrals in Lemma 6.2

In a radial graph the Gauss map has Jacobian pₙ(κ) ρⁿ v. The two
integrands therefore have the common factor pₙ₋ₖ(κ) ρⁿ v. This expression
is smooth in the two-jet of ρ, including at a repeated principal curvature.
No negative powers of the curvatures occur in it.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory
namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {α B : ℝ} {W : ℝ → Slice n}
    {z : Ambient n} {I : Set ℝ} {G : Graph W z I}

def numerator (k : ℕ) (W : ℝ → Slice n) (t : ℝ) :=
  ∫ u, ((W t).p u) ^ (((k : ℝ) - 1) / k) ∂area n

def denominator (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) :=
  ∫ u, φ u.val ^ (-(1 : ℝ) / k) * (W t).p u ∂area n

def Graph.weight (G : Graph W z I) (k : ℕ) (t : ℝ) (u : Directions n) :=
  pk (n-k) ((W t).κ (G.label t u)) * ((G.ρ t u.val)^n * G.v t u)

/-- Change of variables and the elementary bounds in radial coordinates.
The Lipschitz bound concerns one function of the two-jet. -/
structure IntegralCoordinates (k : ℕ) (φ : Ambient n → ℝ) (G : Graph W z I) (B : ℝ) : Prop where
  interval : Convex ℝ I
  order_zero : ∀ t ∈ I, ∀ u : Directions n, G.ρ t u.val ≤ B ∧ |G.net k φ t u * G.v t u| ≤ B
  positive : Positive (fun u : Directions n => φ u.val)
  solves : ∀ t ∈ I, SolvesAt k φ W t
  change : ∀ t ∈ I, ∀ g : Directions n → ℝ, Continuous g →
    (∫ u, g u ∂area n) =
    ∫ u, g ((W t).ν (G.label t u)) *
      (pk n ((W t).κ (G.label t u)) * ((G.ρ t u.val)^n * G.v t u)) ∂area n
  continuous : ∀ t ∈ I, Continuous (G.weight k t)
  bounded : ∀ t ∈ I, ∀ u, |G.weight k t u| ≤ B ∧ |G.F k t u| ≤ B ∧ ‖G.jet 1 t u‖ ≤ B
  lipschitz : ∀ t ∈ I, ∀ r ∈ I, ∀ u, dist (G.weight k t u) (G.weight k r u) ≤
    B * (dist (G.ρ t u.val) (G.ρ r u.val) + dist (G.jet 1 t u) (G.jet 1 r u) +
      dist (G.jet 2 t u) (G.jet 2 r u))


/-- The upper speed bound controls the denominator in the quotient. -/
def massBound (n k : ℕ) (φ : Ambient n → ℝ) (B : ℝ) :=
  ∫ u : Directions n, φ u.val ^ (-(1 : ℝ) / k) * B ^ (-(k : ℝ)) ∂area n

theorem IntegralCoordinates.mass_pos (H : IntegralCoordinates k φ G B) (hb : 0 < B) :
    0 < massBound n k φ B := by
  have : Nonempty (Directions n) := directions_nonempty _
  have h : Positive (fun _ : Directions n => B ^ (-(k : ℝ))) :=
    ⟨continuous_const, fun _ => Real.rpow_pos_of_pos hb _⟩
  exact ((H.positive.power (-(1 : ℝ) / k)).mul h).integral_pos _

theorem IntegralCoordinates.mass_lower (H : IntegralCoordinates k φ G B)
    (hk : 0 < k) (hkn : k ≤ n) (t : ℝ) (ht : t ∈ I) :
    massBound n k φ B ≤ denominator k φ W t := by
  have : Nonempty (Directions n) := directions_nonempty _
  have h := H.solves t ht
  have hf := H.positive.power (-(1 : ℝ) / k)
  apply integral_mono (integrable_cont _ (hf.cont.mul continuous_const))
    (integrable_cont _ (hf.cont.mul (W t).p.continuous))
  intro u
  obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X u).1
  have hc : Embedding.Contact (W t).X u y := fun v =>
    ((Embedding.support_max _ u).2 (mem_range_self v)).trans_eq hy.symm
  obtain ⟨v, rfl⟩ := G.onto t ht y
  rw [← h.outward.unique u _ hc]
  apply mul_le_mul_of_nonneg_left _ (hf.pos _).le
  have hpos := fun i => inv_pos.mp ((h.radii (G.label t v)).1 i)
  have he := ((le_abs_self _).trans (H.bounded t ht v).2.1)
  rw [Graph.F, speedF, curvatureSpeed_eq hkn hpos] at he
  rw [Embedding.density_at_normal h.density (h.radii (G.label t v))]
  have hp := pk_pos hkn ((h.radii (G.label t v)).1)
  refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hp _) he
    (neg_nonpos.mpr (Nat.cast_nonneg k))).trans_eq ?_
  rw [← Real.rpow_mul hp.le, show -(1 : ℝ) / k * -(k : ℝ) = 1 by
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp, Real.rpow_one]

theorem IntegralCoordinates.radial_time (H : IntegralCoordinates k φ G B)
    (he : G.Evolves k φ) (ha : α ∈ Ioo (0 : ℝ) 1) (hb : 0 ≤ B) :
    Temporal I (α / 2) B (fun t (u : Directions n) => G.ρ t u.val) := by
  intro t ht r hr u
  by_cases h : t = r
  · subst r
    rw [dist_self]
    positivity
  have hd : 0 < |t-r| := abs_pos.mpr (sub_ne_zero.mpr h)
  rcases le_total |t-r| 1 with h₀ | h₀
  · have hm := H.interval.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => G.ρ s u.val) (f' := fun s => G.net k φ s u * G.v s u)
      (C := B) (fun s hs => (he s hs u).hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact (H.order_zero s hs u).2) hr ht
    rw [← dist_eq_norm, Real.norm_eq_abs] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hd h₀
        (show α / 2 ≤ 1 by linarith [ha.2])) hb)
  · apply le_trans _ (le_mul_of_one_le_right hb (Real.one_le_rpow h₀ (half_pos ha.1).le))
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (G.positive r hr u).le).trans (H.order_zero t ht u).1,
      (sub_le_self _ (G.positive t ht u).le).trans (H.order_zero r hr u).1⟩

namespace IntegralCoordinates
variable (H : IntegralCoordinates k φ G B)
include H

theorem transform (hkn : k ≤ n) {t : ℝ} (ht : t ∈ I) (g : Directions n → ℝ)
    (hg : Continuous g) :
    (∫ u, g u * (W t).p u ∂area n) =
      ∫ u, g ((W t).ν (G.label t u)) * G.weight k t u ∂area n := by
  rw [H.change t ht (fun u => g u * (W t).p u) (hg.mul (W t).p.continuous)]
  have hs := H.solves t ht
  apply integral_congr_ae
  filter_upwards with u
  have hp := fun i => inv_pos.mp ((hs.radii (G.label t u)).1 i)
  rw [Embedding.density_at_normal hs.density (hs.radii (G.label t u)),
    Graph.weight, ← pk_inv_mul_top hkn hp]
  ring

theorem formulas (hk : 0 < k) (hkn : k ≤ n) {t : ℝ} (ht : t ∈ I)
    (hφ : Positive (fun u : Directions n => φ u.val)) :
    numerator k W t = (∫ u, G.F k t u * G.weight k t u ∂area n) ∧
    denominator k φ W t = ∫ u, G.f k φ t u * G.weight k t u ∂area n := by
  have hs := H.solves t ht
  have hp : Positive (W t).p := by
    refine ⟨(W t).p.continuous, fun u => ?_⟩
    obtain ⟨r, hr, he⟩ := hs.density u
    exact (pk_pos hkn hr.1).trans_eq he
  refine ⟨?_, H.transform hkn ht _ (hφ.power _).cont⟩
  have he (u) : ((W t).p u) ^ (((k : ℝ) - 1) / k) =
      ((W t).p u) ^ (-(1 : ℝ) / k) * (W t).p u := by
    rw [show ((k : ℝ) - 1) / k = -(1 : ℝ) / k + 1 by
      have : (k : ℝ) ≠ 0 := by positivity
      field_simp
      ring, Real.rpow_add_one (hp.pos u).ne']
  unfold numerator
  simp_rw [he]
  rw [H.transform hkn ht _ (hp.power _).cont]
  apply integral_congr_ae
  filter_upwards with u
  rw [Embedding.density_at_normal hs.density (hs.radii (G.label t u)), Graph.F,
    speedF, curvatureSpeed_eq hkn (fun i => inv_pos.mp ((hs.radii (G.label t u)).1 i))]

theorem weight_holder (ha : 0 < α) (hb : 0 ≤ B)
    (h₀ : Temporal I (α / 2) B (fun t (u : Directions n) => G.ρ t u.val))
    (h₁ : Temporal I ((1+α)/2) B (G.jet 1)) (h₂ : Temporal I (α/2) B (G.jet 2)) :
    Temporal I (α / 2) (4 * B^2) (G.weight k) := by
  intro t ht r hr u
  by_cases he : t = r
  · subst r
    rw [dist_self]
    positivity
  have hd : 0 < |t-r| := abs_pos.mpr (sub_ne_zero.mpr he)
  have hg : dist (G.jet 1 t u) (G.jet 1 r u) ≤ 2 * B * |t-r| ^ (α/2) := by
    rcases le_total |t-r| 1 with h | h
    · exact (h₁ t ht r hr u).trans (mul_le_mul (by linarith)
        (Real.rpow_le_rpow_of_exponent_ge hd h (by linarith)) (by positivity) (by positivity))
    have hj := (dist_le_norm_add_norm (G.jet 1 t u) (G.jet 1 r u)).trans
      (add_le_add (H.bounded t ht u).2.2 (H.bounded r hr u).2.2)
    exact hj.trans ((two_mul B).symm.le.trans (le_mul_of_one_le_right
      (by positivity) (Real.one_le_rpow h (by positivity))))
  refine (H.lipschitz t ht r hr u).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h₀ t ht r hr u) hg)
    (h₂ t ht r hr u)) hb).trans_eq ?_
  ring

end IntegralCoordinates

def integralBound (n : ℕ) (B : ℝ) :=
  (area n).real univ * (B * (4 * B^2) + B * B)

theorem integralBound_nonneg (n : ℕ) (h : 0 ≤ B) : 0 ≤ integralBound n B :=
  mul_nonneg measureReal_nonneg (by positivity)

theorem spatial_continuous {f : ℝ → Directions n → ℝ} (ha : 0 < α) (h : Spatial I α B f) :
    ∀ t ∈ I, Continuous (f t) := by
  intro t ht
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun u => h t ht u x)
  have hc : Continuous (fun u => B * dist u x ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const (fun _ => Or.inr ha.le))
  simpa only [dist_self, Real.zero_rpow ha.ne', mul_zero] using hc.tendsto x

theorem IntegralCoordinates.integrate (H : IntegralCoordinates k φ G B)
    {f : ℝ → Directions n → ℝ} (ha : 0 < α) (hf : Parabolic I α B f)
    (hb : ∀ t ∈ I, ∀ u, |f t u| ≤ B) (hw : Temporal I (α / 2) (4 * B^2) (G.weight k))
    (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
    |(∫ u, f t u * G.weight k t u ∂area n) - (∫ u, f r u * G.weight k r u ∂area n)| ≤
      integralBound n B * |t-r| ^ (α/2) := by
  let L := (B * (4 * B^2) + B * B) * |t-r| ^ (α/2)
  have hi (s) (hs : s ∈ I) : Integrable (fun u => f s u * G.weight k s u) (area n) := integrable_cont (area n)
    ((spatial_continuous ha hf.1 s hs).mul (H.continuous s hs))
  rw [← integral_sub (hi t ht) (hi r hr), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi' := (hi t ht).sub (hi r hr)
  refine (integral_mono hi'.norm (integrable_const L) ?_).trans_eq ?_
  · intro u
    have h₁ := hf.2 t ht r hr u
    have h₂ := hw t ht r hr u
    rw [Real.dist_eq] at h₁ h₂
    change ‖f t u * G.weight k t u - f r u * G.weight k r u‖ ≤ L
    rw [Real.norm_eq_abs, show f t u * G.weight k t u - f r u * G.weight k r u =
      f t u * (G.weight k t u - G.weight k r u) + G.weight k r u * (f t u - f r u) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul (hb _ ht u) h₂ (abs_nonneg _) ((abs_nonneg _).trans (hb _ ht u)))
      (mul_le_mul (H.bounded r hr u).1 h₁ (abs_nonneg _) ((abs_nonneg _).trans (hb _ ht u)))).trans_eq ?_
    unfold L
    ring
  · rw [integral_const, smul_eq_mul, integralBound, mul_assoc]

theorem IntegralCoordinates.variations (H : IntegralCoordinates k φ G B)
    (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < α) (hb : 0 ≤ B)
    (hF : Parabolic I α B (G.F k)) (hf : Parabolic I α B (G.f k φ))
    (hf' : ∀ t ∈ I, ∀ u, |G.f k φ t u| ≤ B)
    (h₀ : Temporal I (α / 2) B (fun t (u : Directions n) => G.ρ t u.val))
    (h₁ : Temporal I ((1+α)/2) B (G.jet 1)) (h₂ : Temporal I (α/2) B (G.jet 2))
    (t : ℝ) (ht : t ∈ I) (r : ℝ) (hr : r ∈ I) :
    |numerator k W t - numerator k W r| ≤ integralBound n B * |t-r| ^ (α/2) ∧
    |denominator k φ W t - denominator k φ W r| ≤ integralBound n B * |t-r| ^ (α/2) := by
  obtain ⟨ht₁, ht₂⟩ := H.formulas hk hkn ht H.positive
  obtain ⟨hr₁, hr₂⟩ := H.formulas hk hkn hr H.positive
  rw [ht₁, ht₂, hr₁, hr₂]
  have hw := H.weight_holder ha hb h₀ h₁ h₂
  exact ⟨H.integrate ha hF (fun s hs u => (H.bounded s hs u).2.1) hw t ht r hr,
    H.integrate ha hf hf' hw t ht r hr⟩

end ChristoffelMinkowski.Continuation
