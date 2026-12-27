module

public import ChristoffelMinkowski.LocalTheory
import Mathlib.Tactic.Linarith
/-!
# Radial coordinates on the entire interval in Lemma 6.1

Lemma 5.1 preserves the ball of radius 2δ forward in time for each
admissible center. The upper bound for the multiplier gives a one-sided
bound for the support speed. Thus the same ball persists for a fixed
time before the chosen initial time, provided the flow has existed that
long. This permits an interior estimate starting at the chosen time.
For the remaining intervals we use smoothness on a fixed compact time
interval containing zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

/-- The constants in Sections 3 through 5 along a global solution. -/
structure BoundsAlong (k : ℕ) (φ : Ambient n → ℝ) (P : Continuation.Bounds)
    (W : ℝ → Slice n) (U : ℝ) : Prop where
  size : SizeBounds k φ (W 0) P
  anisotropy : AnisotropyBounds k φ P.G P.H
  geometry : ∀ T : ℝ, 0 < T → Geometry k P W T
  positive : 0 < U
  data : Data k φ P W (Ici 0) U

/-- Only the hypotheses on the prescribed function and the smooth
motion are needed. All constants are independent of the final time. -/
theorem bounds_along (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ (P : Continuation.Bounds) (U : ℝ), BoundsAlong k φ P W U := by
  have hs (T : ℝ) : SolvesOn k φ W 0 T := fun t ht => hw t ht.1
  have hstart : (lifetimes k φ (W 0)).Nonempty := ⟨1,one_pos,W,rfl,hs 1⟩
  have hf : LocalSupports (Space.model n k hk) φ (W 0) := by
    constructor
    · intro T _ V _ hv
      exact Space.finiteSupports hk hv (fun t h => (hv t h).interior) (smooth_supports hv)
    · intro T ht V _ hv
      obtain ⟨r,h₁,h₂⟩ := exists_between ht
      obtain ⟨y⟩ := directions_nonempty n
      obtain ⟨D⟩ := (principal_charts hv).spatial (hk.trans_le hkn) hd hv r ⟨h₁,h₂⟩ y
      exact ⟨D.R⟩
  obtain ⟨g,h,hg,hh,ha⟩ := anisotropy_constants (hk.trans_le hkn) hd
  obtain ⟨P,hG,hH,hb⟩ := finite_size hk hkn hd hstart hf (Newton.stokes n).guanMa g h hg hh
  have ha' : AnisotropyBounds k φ P.G P.H := by rwa [hG,hH]
  have hgeom (T : ℝ) (hT : 0 < T) := hb.geometry hkn hk hd hf ha' T hT W rfl (hs T)
  have hc : ContinuousOn (fun y => speedF k W 0 y) univ :=
    (hgeom 1 one_pos).continuous.comp (f := fun x : Directions n => ((0 : ℝ),x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨⟨le_rfl,one_pos⟩,mem_univ x⟩)
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc
  have hi (y : Directions n) : speedF k W 0 y ≤ D :=
    (le_abs_self _).trans (hD y (mem_univ _))
  let c := P.δ ^ 2 * P.ε
  let Q := P.quadratic n k
  let U := max (max (D / P.δ) (Q / c)) (max (1 / (P.duration / 2)) ((Q + 1) / c)) * P.D
  have hp : Positive (fun u : Directions n => φ u.val) := ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  refine ⟨P,max 1 U,hb,ha',hgeom,one_pos.trans_le (le_max_left _ _),
    data_of_size hkn hp hb rfl (fun t ht => ⟨t+1,hs _,ht,lt_add_one _⟩) ?_⟩
  intro t ht y
  have hT := add_pos_of_nonneg_of_pos (show 0 ≤ t from ht) one_pos
  exact ((hgeom _ hT).upper_bound (hs _) hk hkn hi t ⟨ht,lt_add_one _⟩ y).trans
    (le_max_right _ _)

namespace BoundsAlong

variable (b : BoundsAlong k φ P W U)

include b

theorem centers (ha : 0 ≤ a) : ∃ z, closedBall z (4 * P.δ) ⊆ body (W a) :=
  (b.geometry (a+1) (add_pos_of_nonneg_of_pos ha one_pos)).inradius a ⟨ha,lt_add_one _⟩

/-- Lemma 5.1 applied to the specified center. -/
theorem forward (hk : 0 < k) (hkn : k ≤ n) (ha : 0 ≤ a)
    (hz : closedBall z (4 * P.δ) ⊆ body (W a)) :
    ∀ t ∈ Ico a (a + P.duration), closedBall z (2 * P.δ) ⊆ body (W t) := by
  let T := a + P.duration
  have g := b.geometry T (add_pos_of_nonneg_of_pos ha P.duration_pos)
  have hw : SolvesOn k φ W 0 T := fun t ht => b.data.solves t ht.1
  have hball := g.interior_ball hw hk hkn ⟨ha,lt_add_of_pos_right _ P.duration_pos⟩ P.radius_pos hz
  simpa only [T,Continuation.Bounds.duration,min_self] using hball

/-- A one-sided bound suffices when we move the center backwards in time. -/
theorem support_increment (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ L > 0, ∀ u : Directions n, ∀ t a : ℝ, 0 ≤ t → t < a →
      Embedding.support (W a).X u - Embedding.support (W t).X u ≤ L * (a - t) := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hp : Positive (fun u : Directions n => φ u.val) := ⟨Newton.Smooth.cont hd.smooth,hd.positive⟩
  obtain ⟨F,hF⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hp.power (-(1 : ℝ) / k)).cont.continuousOn
  refine ⟨max 1 (P.M * F),one_pos.trans_le (le_max_left _ _),fun u t a ht ha => ?_⟩
  let s := fun r => Embedding.support (W r).X u
  have hs (r : ℝ) (hr : 0 ≤ r) : HasDerivAt s (deriv s r) r ∧ deriv s r ≤ max 1 (P.M * F) := by
    have hw := b.data.solves r hr
    obtain ⟨y,hy⟩ := (Embedding.support_max (W r).X u).1
    have hu : (W r).ν y = u :=
      hw.outward.unique u y (fun v =>
        ((Embedding.support_max _ u).2 (mem_range_self v)).trans_eq hy.symm)
    have h := support_rate hw y
    rw [hu] at h
    have h₁ : 0 < speedF k W r y :=
      curvatureSpeed_pos k fun i => inv_pos.mp ((hw.radii y).1 i)
    have h₂ : |φ u.val ^ (-(1 : ℝ) / k)| ≤ F := hF u (mem_univ _)
    refine ⟨h.differentiableAt.hasDerivAt,?_⟩
    rw [show deriv s r = _ from h.deriv]
    refine (sub_le_self _ h₁.le).trans (le_trans ?_ (le_max_right _ _))
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul (b.data.multiplier r hr) h₂ (abs_nonneg _) P.multiplier_nonneg))
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope s (deriv s) ha
    (fun r hr => (hs r (ht.trans hr.1)).1.continuousAt.continuousWithinAt)
    (fun r hr => (hs r (ht.trans hr.1.le)).1)
  exact (div_le_iff₀ (sub_pos.mpr ha)).mp (he.ge.trans (hs r (ht.trans hr.1.le)).2)

theorem backward (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ ε > 0, ∀ {a : ℝ} {z : Ambient n}, ε ≤ a → closedBall z (4 * P.δ) ⊆ body (W a) →
      ∀ t ∈ Ioo (a-ε) a, closedBall z (2 * P.δ) ⊆ body (W t) := by
  obtain ⟨L,hL,h⟩ := b.support_increment hd
  let ε := 2 * P.δ / L
  have he : 0 < ε := div_pos (mul_pos zero_lt_two P.radius_pos) hL
  refine ⟨ε,he,?_⟩
  intro a z ha hz t ht
  have ht' := (sub_nonneg.mpr ha).trans ht.1.le
  have hm : L * (a-t) ≤ 2 * P.δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (sub_le_comm.mp ht.1.le)
  have hc := (Curvature.closedBall_iff (s := Embedding.support (W a).X)
    (show 0 ≤ 4 * P.δ by linarith [P.radius_pos]) (fun _ => Iff.rfl)).mp hz
  apply (Curvature.closedBall_iff (s := Embedding.support (W t).X)
    (mul_pos zero_lt_two P.radius_pos).le (fun _ => Iff.rfl)).mpr
  intro u
  linarith only [hc u,h u t a ht' ht.2,hm]

/-- The Hölder estimate for F in Lemma 6.1 includes the left endpoint
for every starting time. Its constants are uniform in both the time and
the center. -/
theorem full_speed (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ β ∈ Ioo (0:ℝ) 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 ≤ a → ∀ z,
      closedBall z (4 * P.δ) ⊆ body (W a) →
      ∀ h : ∀ t ∈ Ico a (a + P.duration), Regular W z t,
      Parabolic (Ico a (a + P.duration)) β K ((graph h).F k) := by
  obtain ⟨ε,hε,hback⟩ := b.backward hd
  obtain ⟨β,hβ,h⟩ := speed_interior hk hkn hd b.size b.anisotropy b.positive.le
  obtain ⟨B,hB,hb⟩ := compact_speed_holder hkn (isCompact_Icc (a := 0) (b := ε + P.duration))
    (W := W) (φ := φ) (k := k) (fun t ht => b.data.solves t ht.1) P.radius_pos hβ
  obtain ⟨C,hC,hc⟩ := h ε hε
  refine ⟨β,hβ,max B C,hB.trans (le_max_left _ _),fun a ha z hz hI => ?_⟩
  have hf := b.forward hk hkn ha hz
  rcases le_total a ε with he | he
  · have hi : Ico a (a + P.duration) ⊆ Icc 0 (ε + P.duration) :=
      fun _ h => ⟨ha.trans h.1,h.2.le.trans (add_le_add_left he _)⟩
    exact (hb hi hf hI).restrict Subset.rfl (le_max_left _ _)
  have hw : SolvesOn k φ W 0 (a + P.duration) := fun t ht => b.data.solves t ht.1
  have hi : ∀ t ∈ Ioo (a-ε) (a + P.duration), closedBall z (2 * P.δ) ⊆ body (W t) := by
    intro t ht
    rcases lt_or_ge t a with h' | h'
    · exact hback he hz t ⟨ht.1,h'⟩
    exact hf t ⟨h',ht.2⟩
  have hp := sub_nonneg.mpr he
  have hu := hc rfl hw hp hi (fun t ht => b.data.speed t (hp.trans ht.1.le)) hI
  rw [sub_add_cancel] at hu
  exact hu.restrict Subset.rfl (le_max_right _ _)

end BoundsAlong
end ChristoffelMinkowski.Spherical.FullInterval

