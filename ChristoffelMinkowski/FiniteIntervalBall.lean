module

public import ChristoffelMinkowski.FiniteIntervalGeometry
import Mathlib.Tactic.Linarith

/-!
# Persistence of the interior ball to earlier times

A one-sided bound on the derivative of the support keeps the ball of
radius $2\delta$ inside the body for a uniform time before the given
center is chosen. Lemma 5.1 gives the forward interval. Both bounds
hold on each given interval of smooth existence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

namespace FiniteGeometry

variable (b : FiniteGeometry k φ P W U)

include b

theorem centers (hw : SolvesOn k φ W 0 T) (ha : a ∈ Ico 0 T) :
    ∃ z, closedBall z (4 * P.δ) ⊆ body (W a) :=
  (b.geometry _ (ha.1.trans_lt ha.2) hw).inradius a ha

theorem forward (hk : 0 < k) (hkn : k ≤ n) (hw : SolvesOn k φ W 0 T)
    (ha : a ∈ Ico 0 T) (hz : closedBall z (4 * P.δ) ⊆ body (W a)) :
    ∀ t ∈ times P a T, closedBall z (2 * P.δ) ⊆ body (W t) :=
  (b.geometry _ (ha.1.trans_lt ha.2) hw).interior_ball hw hk hkn ha P.radius_pos hz

theorem support_increment (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ L > 0, ∀ {T : ℝ}, SolvesOn k φ W 0 T → ∀ u : Directions n, ∀ t a : ℝ,
      0 ≤ t → t < a → a < T →
      Embedding.support (W a).X u - Embedding.support (W t).X u ≤ L * (a - t) := by
  have := directions_nonempty n
  have hp : Positive (fun u : Directions n => φ u.val) := ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  obtain ⟨F,hF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hp.power (-(1 : ℝ) / k)).cont.continuousOn
  refine ⟨max 1 (P.M * F),one_pos.trans_le (le_max_left _ _),?_⟩
  intro T hw u t a ht ha hT
  let s := fun r => Embedding.support (W r).X u
  have hs (r : ℝ) (hr : r ∈ Icc t a) :
      HasDerivAt s (deriv s r) r ∧ deriv s r ≤ max 1 (P.M * F) := by
    have hi : r ∈ Ico 0 T := ⟨ht.trans hr.1,hr.2.trans_lt hT⟩
    have h := hw r hi
    obtain ⟨y,hy⟩ := (Embedding.support_max (W r).X u).1
    have hu : (W r).ν y = u :=
      h.outward.unique u y (fun v =>
        ((Embedding.support_max _ u).2 (mem_range_self v)).trans_eq hy.symm)
    have hrate := support_rate h y
    rw [hu] at hrate
    have h₁ : 0 < speedF k W r y :=
      curvatureSpeed_pos k fun i => inv_pos.mp ((h.radii y).1 i)
    have h₂ : |φ u.val ^ (-(1 : ℝ) / k)| ≤ F := hF u (mem_univ _)
    refine ⟨hrate.differentiableAt.hasDerivAt,?_⟩
    rw [show deriv s r = _ from hrate.deriv]
    refine (sub_le_self _ h₁.le).trans (le_trans ?_ (le_max_right _ _))
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul (b.data.multiplier r (domain_of_solves hw hi)) h₂ (abs_nonneg _)
        P.multiplier_nonneg))
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope s (deriv s) ha
    (fun r hr => (hs r hr).1.continuousAt.continuousWithinAt)
    (fun r hr => (hs r (Ioo_subset_Icc_self hr)).1)
  exact (div_le_iff₀ (sub_pos.mpr ha)).mp (he.ge.trans (hs r (Ioo_subset_Icc_self hr)).2)

/-- The backward time is also chosen so that twice this time lies
strictly inside the short interval of existence. -/
theorem backward (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ ε > 0, (∀ t ∈ Icc 0 (2*ε), SolvesAt k φ W t) ∧
      ∀ {T a : ℝ} {z : Ambient n}, SolvesOn k φ W 0 T → a ∈ Ico 0 T →
        closedBall z (4 * P.δ) ⊆ body (W a) → ε ≤ a →
        ∀ t ∈ Ioo (a-ε) a, closedBall z (2 * P.δ) ⊆ body (W t) := by
  obtain ⟨L,hL,h⟩ := b.support_increment hd
  obtain ⟨S,hS,hs⟩ := b.start
  let ε := min (2 * P.δ / L) (S/4)
  have he : 0 < ε := lt_min (div_pos (mul_pos zero_lt_two P.radius_pos) hL) (by positivity)
  have he' : 2*ε < S := by linarith [show ε ≤ S/4 from min_le_right _ _]
  refine ⟨ε,he,fun t ht => hs t ⟨ht.1,ht.2.trans_lt he'⟩,?_⟩
  intro T a z hw ha hz hε t ht
  have ht' := (sub_nonneg.mpr hε).trans ht.1.le
  have hm : L * (a-t) ≤ 2 * P.δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp ((sub_le_comm.mp ht.1.le).trans (min_le_left _ _))
  have hc := (Curvature.closedBall_iff (s := Embedding.support (W a).X)
    (show 0 ≤ 4 * P.δ by linarith [P.radius_pos]) (fun _ => Iff.rfl)).mp hz
  apply (Curvature.closedBall_iff (s := Embedding.support (W t).X)
    (mul_pos zero_lt_two P.radius_pos).le (fun _ => Iff.rfl)).mpr
  intro u
  linarith only [hc u,h hw u t a ht' ht.2 ha.2,hm]

end FiniteGeometry
end ChristoffelMinkowski.Spherical.FullInterval
