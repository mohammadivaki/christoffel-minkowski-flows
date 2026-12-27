module

public import ChristoffelMinkowski.CurvatureEstimates
public import ChristoffelMinkowski.MultiplierVariation
public import ChristoffelMinkowski.SupportBounds
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniqueness for the scalar support function evolution

For two solutions of (1.4) on a common time interval we estimate the uniform
norm of their difference. We separate the Lipschitz bound for the global
term from the comparison of principal radii at a spatial maximum.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace ChristoffelMinkowski

variable {n k : ℕ} {ρ d : ℝ}

/-- If every principal radius is at least ρ, adding d to each radius
decreases the local curvature speed by at most d / ρ². The same estimate
holds for smaller new radii as long as each is at least ρ. -/
theorem local_speed_difference {r R : Fin n → ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hρ : 0 < ρ) (hd : 0 ≤ d)
    (hr : ∀ i, ρ ≤ r i) (hR : ∀ i, ρ ≤ R i) (hord : ∀ i, r i ≤ R i + d) :
    (pk k R) ^ (-(1 : ℝ) / k) - (pk k r) ^ (-(1 : ℝ) / k) ≤ (1 / ρ^2) * d := by
  let e := -(1 : ℝ) / k
  have he : e ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg k)
  have he' : (k : ℝ) * e = -1 := by
    unfold e
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  have hpr := pk_pos hkn (fun i => hρ.trans_le (hr i))
  have hpR := pk_pos hkn (fun i => hρ.trans_le (hR i))
  have hscale {a : ℝ} (ha : 0 < a) : (a^k) ^ e = a⁻¹ := by
    rw [← Real.rpow_natCast_mul ha.le, he', Real.rpow_neg_one]
  have hbound : (pk k r) ^ e ≤ ρ⁻¹ := by
    have hc : (1 : ℝ) ≤ (n.choose k : ℝ) := by
      exact_mod_cast Nat.one_le_of_lt (Nat.choose_pos hkn)
    have hpow : ρ^k ≤ pk k r := by
      refine le_trans ?_ (pk_mono k (fun _ => hρ.le) hr)
      rw [pk_const]
      exact le_mul_of_one_le_left (pow_pos hρ k).le hc
    exact (Real.rpow_le_rpow_of_nonpos (pow_pos hρ _) hpow he).trans_eq (hscale hρ)
  let a := 1 + d / ρ
  have ha : 0 < a := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hd hρ.le)
  have hcomp (i : Fin n) : r i ≤ a * R i := by
    have hm := mul_le_mul_of_nonneg_left (hR i) (div_nonneg hd hρ.le)
    rw [div_mul_cancel₀ _ hρ.ne'] at hm
    unfold a
    rw [add_mul, one_mul]
    exact (hord i).trans (add_le_add_right hm _)
  have hcmp := Real.rpow_le_rpow_of_nonpos hpr
    (pk_mono k (fun i => hρ.le.trans (hr i)) hcomp) he
  rw [pk_scale, Real.mul_rpow (pow_pos ha _).le hpR.le, hscale ha,
    inv_mul_le_iff₀ ha] at hcmp
  calc
    _ ≤ a * (pk k r) ^ e - (pk k r) ^ e := sub_le_sub hcmp le_rfl
    _ = d / ρ * (pk k r) ^ e := by unfold a; ring
    _ ≤ d / ρ * ρ⁻¹ := mul_le_mul_of_nonneg_left hbound (div_nonneg hd hρ.le)
    _ = _ := by ring

variable {X : Type*} [TopologicalSpace X] {s z : ℝ → C(X, ℝ)}
    {p q : ℝ → X → ℝ} {T M L B : ℝ}

/-- The two principal frames need not agree. Their principal radii are
listed in the order required by eigenvalue comparison at a maximum of s − z. -/
def RadiusComparison (n k : ℕ) (ρ : ℝ) (s z : ℝ → C(X, ℝ)) (p q : ℝ → X → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ u, IsMaxOn (fun v => s t v - z t v) univ u → 0 < s t u - z t u →
    ∃ r R : Fin n → ℝ, p t u = pk k r ∧ q t u = pk k R ∧
      (∀ i, ρ ≤ r i) ∧ (∀ i, ρ ≤ R i) ∧ ∀ i, r i ≤ R i + (s t u - z t u)

/-- One-sided estimate for the local term at a positive spatial maximum. -/
def LocalSpeedEstimate (k : ℕ) (L : ℝ) (s z : ℝ → C(X, ℝ)) (p q : ℝ → X → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ioc 0 T, ∀ u, IsMaxOn (fun v => s t v - z t v) univ u → 0 < s t u - z t u →
    (q t u) ^ (-(1 : ℝ) / k) - (p t u) ^ (-(1 : ℝ) / k) ≤ L * (s t u - z t u)

theorem RadiusComparison.localSpeed (hk : 0 < k) (hkn : k ≤ n) (hρ : 0 < ρ)
    (h : RadiusComparison n k ρ s z p q T) :
    LocalSpeedEstimate k (1 / ρ^2) s z p q T := by
  intro t ht u hu hp
  obtain ⟨r, R, he, he', hr, hR, hle⟩ := h t ht u hu hp
  rw [he, he']
  exact local_speed_difference hk hkn hρ hp.le hr hR hle

variable [CompactSpace X] [MeasurableSpace X] {ω : Measure X} {φ : X → ℝ}

/-- The scalar evolution law at each fixed normal direction. -/
structure ScalarFlow (ω : Measure X) (k : ℕ) (φ : X → ℝ)
    (s : ℝ → C(X, ℝ)) (p : ℝ → X → ℝ) (T : ℝ) : Prop where
  cont : ContinuousOn s (Icc 0 T)
  motion : ∀ t ∈ Ioc 0 T, ∀ u, HasDerivAt (fun v => s v u) (speed ω k (p t) φ u) t

/-- Evaluation at a fixed normal direction converts the motion in the support
function space into the scalar equation. -/
theorem ScalarFlow.of_flowAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)} {x : ℝ → E}
    (h : ∀ t ∈ Icc 0 T, FlowAt ω k φ S P x t) :
    ScalarFlow ω k φ (fun t => S (x t)) (fun t => P (x t)) T := by
  constructor
  · intro t ht
    obtain ⟨_, hv, _⟩ := (h t ht).motion
    exact (S.hasFDerivAt.comp_hasDerivAt t hv).continuousAt.continuousWithinAt
  · intro t ht u
    obtain ⟨v, hv, he⟩ := (h t ⟨ht.1.le, ht.2⟩).motion
    rw [← he u]
    exact (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt t
      (S.hasFDerivAt.comp_hasDerivAt t hv)

/-- At a positive maximum of the absolute difference, take the larger support
function first. The exponential factor absorbs the growth of the two speed terms. -/
private theorem derivative_at_maximum
    (hφ : Positive φ) (hB : ∀ u, φ u ^ (-(1 : ℝ) / k) ≤ B) (hM : 0 ≤ M)
    (hs : ScalarFlow ω k φ s p T) (hz : ScalarFlow ω k φ z q T)
    (hL : LocalSpeedEstimate k L s z p q T)
    {t : ℝ} (ht : t ∈ Ioc 0 T) (u : X)
    (hμ : |multiplier ω k (p t) φ - multiplier ω k (q t) φ| ≤ M * ‖s t - z t‖)
    (hd : 0 < s t u - z t u) (hm : ∀ v, |s t v - z t v| ≤ s t u - z t u) :
    ∃ d : ℝ, HasDerivAt
      (fun r => Real.exp (-(M * B + L) * r) * |s r u - z r u|) d t ∧ d ≤ 0 := by
  have hn : ‖s t - z t‖ ≤ s t u - z t u := by
    refine ((s t - z t).norm_le hd.le).mpr fun v => ?_
    simpa only [Real.norm_eq_abs, sub_apply] using hm v
  have hm' : IsMaxOn (fun v => s t v - z t v) univ u :=
    fun v _ => (le_abs_self _).trans (hm v)
  have hglobal : (multiplier ω k (p t) φ - multiplier ω k (q t) φ) * φ u ^ (-(1 : ℝ) / k)
      ≤ (M * (s t u - z t u)) * B := by
    exact mul_le_mul ((le_abs_self _).trans (hμ.trans (mul_le_mul_of_nonneg_left hn hM)))
      (hB u) ((hφ.power _).pos u).le (mul_nonneg hM hd.le)
  have hv : speed ω k (p t) φ u - speed ω k (q t) φ u ≤ (M * B + L) * (s t u - z t u) := by
    unfold speed
    linarith only [hglobal, hL t ht u hm' hd]
  have htime := (hs.motion t ht u).sub (hz.motion t ht u)
  have habs : HasDerivAt (fun r => |s r u - z r u|)
      (speed ω k (p t) φ u - speed ω k (q t) φ u) t := by
    apply htime.congr_of_eventuallyEq
    filter_upwards [htime.continuousAt.eventually (lt_mem_nhds hd)] with r hr
    exact abs_of_pos hr
  have he := ((hasDerivAt_id' t).const_mul (-(M * B + L))).exp
  rw [mul_one] at he
  refine ⟨_, he.mul habs, ?_⟩
  rw [abs_of_pos hd]
  linarith only [mul_le_mul_of_nonneg_left hv (Real.exp_pos (-(M * B + L) * t)).le]

/-- Uniform stability for (1.4) under a Lipschitz estimate for the multiplier
and a one-sided estimate for the local term in each order. -/
theorem scalar_stability
    (hφ : Positive φ) (hB : ∀ u, φ u ^ (-(1 : ℝ) / k) ≤ B) (hM : 0 ≤ M)
    (hs : ScalarFlow ω k φ s p T) (hz : ScalarFlow ω k φ z q T)
    (hμ : ∀ t ∈ Ioc 0 T,
      |multiplier ω k (p t) φ - multiplier ω k (q t) φ| ≤ M * ‖s t - z t‖)
    (h₁ : LocalSpeedEstimate k L s z p q T) (h₂ : LocalSpeedEstimate k L z s q p T) :
    ∀ t ∈ Icc 0 T, ‖s t - z t‖ ≤ Real.exp ((M * B + L) * t) * ‖s 0 - z 0‖ := by
  intro t ht
  let A := M * B + L
  let w (r : ℝ) (u : X) := Real.exp (-A * r) * |s r u - z r u|
  have hc : ContinuousOn (fun y : ℝ × X => w y.1 y.2) (Icc 0 t ×ˢ univ) := by
    have hm : MapsTo Prod.fst (Icc 0 t ×ˢ (univ : Set X)) (Icc 0 T) :=
      fun _ hy => ⟨hy.1.1, hy.1.2.trans ht.2⟩
    have hcs := (hs.cont.comp continuous_fst.continuousOn hm).eval continuous_snd.continuousOn
    have hcz := (hz.cont.comp continuous_fst.continuousOn hm).eval continuous_snd.continuousOn
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
      (hcs.sub hcz).abs
  have hinit (u : X) : w 0 u ≤ ‖s 0 - z 0‖ := by
    simpa [w, Real.norm_eq_abs] using (s 0 - z 0).norm_coe_le_norm u
  have hder (r : ℝ) (hr : r ∈ Ioc 0 t) (u : X) (hu : IsMaxOn (w r) univ u)
      (hbig : ‖s 0 - z 0‖ + 0 * (r - 0) < w r u) :
      ∃ d : ℝ, HasDerivAt (fun a => w a u) d r ∧ d ≤ 0 := by
    have hrT : r ∈ Ioc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
    have habs : ∀ v, |s r v - z r v| ≤ |s r u - z r u| := fun v =>
      le_of_mul_le_mul_left (hu (mem_univ v)) (Real.exp_pos (-A * r))
    have hne : s r u ≠ z r u := by
      intro he
      simp only [w, he, sub_self, abs_zero, mul_zero, zero_mul, add_zero] at hbig
      exact hbig.not_ge (norm_nonneg _)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hμ' : |multiplier ω k (q r) φ - multiplier ω k (p r) φ| ≤ M * ‖z r - s r‖ := by
        rw [abs_sub_comm, norm_sub_rev]
        exact hμ r hrT
      have hmax (v : X) : |z r v - s r v| ≤ z r u - s r u := by
        rw [abs_sub_comm]
        exact (habs v).trans_eq ((abs_sub_comm _ _).trans (abs_of_pos (sub_pos.mpr hlt)))
      obtain ⟨d, hd, hn⟩ := derivative_at_maximum hφ hB hM hz hs h₂ hrT u hμ'
        (sub_pos.mpr hlt) hmax
      refine ⟨d, hd.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_), hn⟩
      exact congrArg (Real.exp (-A * a) * ·) (abs_sub_comm _ _)
    · exact derivative_at_maximum hφ hB hM hs hz h₁ hrT u (hμ r hrT) (sub_pos.mpr hgt)
        (fun v => (habs v).trans_eq (abs_of_pos (sub_pos.mpr hgt)))
  refine ((s t - z t).norm_le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mpr fun u => ?_
  have h := Curvature.affine_comparison ht.1 hc hinit hder u
  rw [zero_mul, add_zero] at h
  unfold w at h
  rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
  simpa only [Real.norm_eq_abs, sub_apply] using h

/-- Equal initial supports imply equality throughout the common interval of existence. -/
theorem scalar_unique (hφ : Positive φ) (hM : 0 ≤ M)
    (hs : ScalarFlow ω k φ s p T) (hz : ScalarFlow ω k φ z q T)
    (hμ : ∀ t ∈ Ioc 0 T,
      |multiplier ω k (p t) φ - multiplier ω k (q t) φ| ≤ M * ‖s t - z t‖)
    (h₁ : LocalSpeedEstimate k L s z p q T) (h₂ : LocalSpeedEstimate k L z s q p T)
    (h₀ : s 0 = z 0) : ∀ t ∈ Icc 0 T, s t = z t := by
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
    (hφ.power (-(1 : ℝ) / k)).cont.continuousOn
  intro t ht
  have h := scalar_stability hφ (B := B) (fun u => hB ⟨u, mem_univ _, rfl⟩) hM
    hs hz hμ h₁ h₂ t ht
  rwa [h₀, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h

/-- Uniqueness for the scalar support function equation under comparison of the
principal radii at spatial maxima and a uniform Lipschitz bound on the multiplier. -/
theorem scalar_unique_of_radii (hk : 0 < k) (hkn : k ≤ n) (hφ : Positive φ)
    (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hs : ScalarFlow ω k φ s p T) (hz : ScalarFlow ω k φ z q T)
    (hμ : ∀ t ∈ Ioc 0 T,
      |multiplier ω k (p t) φ - multiplier ω k (q t) φ| ≤ M * ‖s t - z t‖)
    (h₁ : RadiusComparison n k ρ s z p q T) (h₂ : RadiusComparison n k ρ z s q p T)
    (h₀ : s 0 = z 0) : ∀ t ∈ Icc 0 T, s t = z t :=
  scalar_unique hφ hM hs hz hμ (h₁.localSpeed hk hkn hρ) (h₂.localSpeed hk hkn hρ) h₀

/-- For the support function paths in Section 4, bounds on the variation along
the interpolating segments suffice for the Lipschitz estimate. -/
theorem scalar_unique_of_segment [OpensMeasurableSpace X] [IsFiniteMeasure ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)} {x y : ℝ → E} {δ N A : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hφ : Positive φ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hx : ∀ t ∈ Icc 0 T, FlowAt ω k φ S P x t)
    (hy : ∀ t ∈ Icc 0 T, FlowAt ω k φ S P y t)
    (hseg : ∀ t ∈ Ioc 0 T, ∀ a ∈ Icc (0 : ℝ) 1,
      MultiplierBound ω k φ S P (x t + a • (y t - x t)) δ N A B)
    (h₁ : RadiusComparison n k ρ (fun t => S (x t)) (fun t => S (y t))
      (fun t => P (x t)) (fun t => P (y t)) T)
    (h₂ : RadiusComparison n k ρ (fun t => S (y t)) (fun t => S (x t))
      (fun t => P (y t)) (fun t => P (x t)) T)
    (h₀ : S (x 0) = S (y 0)) : ∀ t ∈ Icc 0 T, S (x t) = S (y t) := by
  let M := A / δ + N * B / δ ^ 2
  refine scalar_unique_of_radii hk hkn hφ hρ (le_max_left 0 M)
    (ScalarFlow.of_flowAt hx) (ScalarFlow.of_flowAt hy) ?_ h₁ h₂ h₀
  intro t ht
  exact (multiplier_lipschitz hk hδ (hseg t ht)).trans
    (mul_le_mul_of_nonneg_right (le_max_right 0 M) (norm_nonneg _))

namespace Support

open Metric
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K J : Set V} {h g : sphere (0 : V) 1 → ℝ}

/-- Projection onto a compact convex set separates an exterior point from the
set by a unit normal. -/
theorem IsSupport.subset_of_le (hh : IsSupport K h) (hg : IsSupport J g)
    (hne : J.Nonempty) (hj : IsCompact J) (hc : Convex ℝ J) (hle : h ≤ g) :
    K ⊆ J := by
  intro x hx
  obtain ⟨y, hy, hm⟩ := exists_norm_eq_iInf_of_complete_convex hne hj.isComplete hc x
  by_contra he
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun heq => he (heq ▸ hy)))
  let u : sphere (0 : V) 1 := ⟨‖x - y‖⁻¹ • (x - y), by simp [norm_smul, hn.ne']⟩
  obtain ⟨z, hz, hez⟩ := (hg u).1
  have hp := (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hm z hz
  have hi : ⟪x, ‖x - y‖⁻¹ • (x - y)⟫ ≤ ⟪z, ‖x - y‖⁻¹ • (x - y)⟫ :=
    ((hh.inner_le hx u).trans (hle u)).trans_eq hez.symm
  rw [real_inner_smul_right, real_inner_smul_right] at hi
  have hxy := le_of_mul_le_mul_left hi (inv_pos.mpr hn)
  have hsq : ‖x - y‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    rw [real_inner_comm, inner_sub_left] at hp
    exact (sub_le_sub hxy le_rfl).trans hp
  exact (sq_pos_of_pos hn).not_ge hsq

/-- Equality of support functions implies equality of the compact convex bodies. -/
theorem IsSupport.eq_of_eq (hh : IsSupport K h) (hg : IsSupport J g)
    (hk : K.Nonempty) (hj : J.Nonempty) (hK : IsCompact K) (hJ : IsCompact J)
    (hcK : Convex ℝ K) (hcJ : Convex ℝ J) (he : h = g) : K = J :=
  Subset.antisymm (hh.subset_of_le hg hj hJ hcJ he.le) (hg.subset_of_le hh hk hK hcK he.ge)

end Support
end ChristoffelMinkowski
