module

public import ChristoffelMinkowski.Main
public import ChristoffelMinkowski.Supplement.Stationary
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Normed.Group.BallSphere

/-!
# Round solutions of the support function flow

We verify the first moment condition for constant data on the unit sphere and
the hypotheses of the compactness argument in Section 6. For an arbitrary initial
center we include the center in the state and compute the centroid by reflection.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Round

abbrev Ambient (n : ℕ) := Spherical.Ambient n

abbrev Sphere (n : ℕ) := Spherical.Directions n

/-- Spherical measure induced by Lebesgue measure in dimension n + 1. -/
abbrev area (n : ℕ) : Measure (Sphere n) :=
  Spherical.area n

theorem sphere_nonempty (n : ℕ) : Nonempty (Sphere n) :=
  Spherical.directions_nonempty n

attribute [local instance] sphere_nonempty

open scoped Pointwise in
/-- Negation preserves spherical measure because it preserves the volume of every cone. -/
theorem antipodal (n : ℕ) : Measure.map Neg.neg (area n) = area n := by
  ext A hA
  have he : Subtype.val '' (Neg.neg ⁻¹' A) = -(Subtype.val '' A) := by
    ext x
    rw [Set.mem_neg]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, hu, rfl⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨-u, by simpa using hu, ?_⟩
      rw [coe_neg_sphere, h, neg_neg]
  rw [Measure.map_apply measurable_neg hA, Measure.toSphere_apply' _ (measurable_neg hA),
    Measure.toSphere_apply' _ hA, he, Set.smul_neg, Measure.measure_neg]

/-- Every continuous even density satisfies (1.2). -/
theorem moment_zero_of_even {n : ℕ} {φ : Sphere n → ℝ} (hc : Continuous φ)
    (he : ∀ u, φ (-u) = φ u) :
    (∫ u, φ u • (u : Ambient n) ∂area n) = 0 := by
  have hf : Continuous (fun u : Sphere n => φ u • (u : Ambient n)) :=
    hc.smul continuous_subtypeVal
  have h := integral_map (μ := area n) (φ := Neg.neg) measurable_neg.aemeasurable
    hf.aestronglyMeasurable
  simp only [antipodal, he, coe_neg_sphere, smul_neg, integral_neg] at h
  have hz : (2 : ℝ) • (∫ u, φ u • (u : Ambient n) ∂area n) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h
  exact (smul_eq_zero.mp hz).resolve_left two_ne_zero

theorem moment_zero (n : ℕ) (b : ℝ) :
    (∫ u : Sphere n, b • (u : Ambient n) ∂area n) = 0 :=
  moment_zero_of_even (φ := fun _ => b) continuous_const (fun _ => rfl)

/-- Support functions of centered balls, extended linearly to signed radii. -/
def S (n : ℕ) : ℝ →L[ℝ] C(Sphere n, ℝ) := ContinuousLinearMap.const ℝ _

@[simp] theorem S_apply (n : ℕ) (a : ℝ) (u : Sphere n) : S n a u = a := rfl

variable {n k : ℕ} {a b : ℝ}

theorem support_ball (ha : 0 ≤ a) (u : Sphere n) :
    IsGreatest ((fun x => ⟪x, (u : Ambient n)⟫) '' closedBall 0 a) (S n a u) := by
  have hu : ‖(u : Ambient n)‖ = 1 := by simp
  constructor
  · refine ⟨a • (u : Ambient n), ?_, ?_⟩
    · simp [mem_closedBall, norm_smul, hu, Real.norm_of_nonneg ha]
    · simp [real_inner_smul_left, hu]
  · rintro _ ⟨x, hx, rfl⟩
    exact (real_inner_le_norm x (u : Ambient n)).trans (by simpa [hu, mem_closedBall] using hx)

/-- The area density in the model with all n principal radii equal to a. -/
def P (n k : ℕ) (a : ℝ) : C(Sphere n, ℝ) := S n (pk k (fun _ : Fin n => a))

theorem P_apply (n k : ℕ) (a : ℝ) (u : Sphere n) :
    P n k a u = (n.choose k : ℝ) * a ^ k := pk_const n k a

theorem P_positive (hkn : k ≤ n) (ha : 0 < a) : Positive (P n k a) :=
  ⟨(P n k a).continuous, fun _ => pk_pos hkn (fun _ => ha)⟩

theorem P_scale (n k : ℕ) (a t : ℝ) : P n k (t • a) = t ^ k • P n k a := by
  ext u
  exact pk_scale k t (fun _ : Fin n => a)

theorem P_injective (hk : 0 < k) (hkn : k ≤ n) : InjOn (P n k) (Ioi 0) := by
  intro x hx y hy he
  have h := DFunLike.congr_fun he (Classical.arbitrary (Sphere n))
  rw [P_apply, P_apply] at h
  exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) hk.ne').mp
    (mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.choose_pos hkn) : (0 : ℝ) < _).ne' h)

theorem P_deriv (n k : ℕ) (a : ℝ) :
    HasDerivAt (P n k) (S n ((n.choose k : ℝ) * (k * a ^ (k - 1)))) a := by
  have hd : HasDerivAt (fun y : ℝ => (n.choose k : ℝ) * y ^ k)
      ((n.choose k : ℝ) * (k * a ^ (k - 1))) a := by
    simpa using ((hasDerivAt_id' a).pow k).const_mul (n.choose k : ℝ)
  have he : P n k = S n ∘ (fun y : ℝ => (n.choose k : ℝ) * y ^ k) := by
    ext y u
    exact P_apply n k y u
  rw [he]
  exact (S n).hasFDerivAt.comp_hasDerivAt a hd

theorem P_continuous (n k : ℕ) : Continuous (P n k) :=
  continuous_iff_continuousAt.mpr fun a => (P_deriv n k a).continuousAt

/-- Symmetry of the first variation in the one-dimensional space of constant functions. -/
theorem symmetric (n : ℕ) (c : ℝ) :
    SymmetricVariation (area n) (S n) (ContinuousLinearMap.toSpanSingleton ℝ (S n c)) := by
  intro y z
  unfold pairing
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => mul_left_comm y z c

theorem flowAt (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    FlowAt (area n) k (fun _ => b) (S n) (P n k) (fun _ => a) t where
  positive := P_positive hkn ha
  motion := ⟨0, hasDerivAt_const t a, fun u => (round_stationary (area n) hk hkn ha hb u).symm⟩
  scale := fun c _ => P_scale n k a c
  linearization := ⟨_, (P_deriv n k a).hasFDerivAt, symmetric n _⟩

/-- For constant data the sphere of radius a stays fixed for all time.
Its center is already the origin. -/
theorem translatedFlow (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) :
    TranslatedFlow (area n) k (fun _ => b) (S n) (P n k) (fun _ => a) (fun _ => a) where
  flow := fun t _ => flowAt hk hkn ha hb t
  translation := by intros; simp
  moment := by intros; simp [pairing]

theorem S_injective (n : ℕ) : Function.Injective (S n) :=
  fun _ _ h => DFunLike.congr_fun h (Classical.arbitrary (Sphere n))

/-- The compact interval of radii [a/2, 2a] satisfies the hypotheses of the
convergence argument. The limiting scale is the quotient in (6.6). -/
theorem convergence (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun _ : ℝ => a) atTop (𝓝 a) ∧
    ∀ u, P n k a u =
      (pairing (area n) (S n a) (P n k a) / pairing (area n) (S n a) (fun _ => b)) * b := by
  have hφ : Positive (fun _ : Sphere n => b) := ⟨continuous_const, fun _ => hb⟩
  have hK : IsCompact (Icc (a / 2) (2 * a)) := isCompact_Icc
  have hsub : Icc (a / 2) (2 * a) ⊆ Ioi 0 :=
    fun _ hy => (half_pos ha).trans_le hy.1
  have hm : a ∈ Icc (a / 2) (2 * a) := ⟨by linarith, by linarith⟩
  obtain ⟨y, _, hlim, _, he⟩ := convergence_of_compact_flow hk hφ
    (translatedFlow hk hkn ha hb) hK (fun _ _ => hm) (P_continuous n k).continuousOn
    (fun _ hy => P_positive hkn (hsub hy))
    (fun y hy => ⟨(S n y).continuous, fun _ => hsub hy⟩)
    ((P_injective hk hkn).mono hsub) id uniformContinuous_id (S_injective n).injOn
    (fun _ _ => rfl)
  have hy : y = a := tendsto_nhds_unique hlim tendsto_const_nhds
  subst y
  exact ⟨hlim, he⟩

/-- Uniqueness within the class of positive round solutions. -/
theorem translated_unique (hk : 0 < k) (hkn : k ≤ n) (hb : 0 < b)
    {x z : ℝ → ℝ} (h : TranslatedFlow (area n) k (fun _ => b) (S n) (P n k) x z)
    (hx : ∀ t, 0 ≤ t → 0 < x t) (hz : ∀ t, 0 ≤ t → 0 < z t)
    {t : ℝ} (ht : 0 ≤ t) : x t = x 0 ∧ z t = x 0 := by
  have hd (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) : HasDerivWithinAt x 0 (Ici 0) r := by
    obtain ⟨v, hv, he⟩ := (h.flow r hr).motion
    let u := Classical.arbitrary (Sphere n)
    have hv₀ : v = 0 := (he u).trans (round_stationary (area n) hk hkn (hx r hr) hb u)
    exact hv₀ ▸ hv.hasDerivWithinAt
  have hconst := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (fun _ _ => le_of_eq norm_zero)
    (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  exact ⟨hconst, ((P_injective hk hkn) (hz t ht) (hx t ht) (h.density_eq ht)).trans hconst⟩

/-- The factor in (6.6) equals the prescribed density ratio on a sphere. -/
theorem scale_eq (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) :
    pairing (area n) (S n a) (P n k a) / pairing (area n) (S n a) (fun _ => b) =
      (n.choose k : ℝ) * a ^ k / b := by
  rw [eq_div_iff hb.ne']
  exact ((convergence hk hkn ha hb).2 (Classical.arbitrary (Sphere n))).symm.trans
    (P_apply n k a _)

/-- Dilation of the limiting sphere by the inverse kth root of the factor in (6.6)
solves the prescribed equation for any positive constant density. -/
theorem normalized_limit (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) :
    let γ := pairing (area n) (S n a) (P n k a) / pairing (area n) (S n a) (fun _ => b)
    0 < γ ∧ ∀ u, P n k (γ ^ (-(1 : ℝ) / k) * a) u = b := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hγ := (scale_eq hk hkn ha hb).symm ▸ div_pos (mul_pos hc (pow_pos ha k)) hb
  exact ⟨hγ, normalize_density (φ := fun _ => b) hk hγ (fun t _ => P_scale n k a t)
    (convergence hk hkn ha hb).2⟩

namespace Translations

/-- A ball parametrized by its radius and its center. -/
abbrev State (n : ℕ) := ℝ × Ambient n

def support (n : ℕ) : State n →L[ℝ] C(Sphere n, ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨fun u => x.1 + ⟪x.2, (u : Ambient n)⟫,
        continuous_const.add (continuous_const.inner continuous_subtypeVal)⟩
      map_add' := by
        intro x y
        ext u
        change x.1 + y.1 + ⟪x.2 + y.2, (u : Ambient n)⟫ =
          (x.1 + ⟪x.2, (u : Ambient n)⟫) + (y.1 + ⟪y.2, (u : Ambient n)⟫)
        rw [inner_add_left, add_add_add_comm]
      map_smul' := by
        intro c x
        ext u
        change c * x.1 + ⟪c • x.2, (u : Ambient n)⟫ =
          c * (x.1 + ⟪x.2, (u : Ambient n)⟫)
        rw [real_inner_smul_left, mul_add] }

@[simp] theorem support_apply (x : State n) (u : Sphere n) :
    support n x u = x.1 + ⟪x.2, (u : Ambient n)⟫ := rfl

theorem support_ball (ha : 0 ≤ a) (c : Ambient n) (u : Sphere n) :
    IsGreatest ((fun x => ⟪x, (u : Ambient n)⟫) '' closedBall c a) (support n (a, c) u) := by
  obtain ⟨⟨y, hy, he⟩, hle⟩ := Round.support_ball ha u
  constructor
  · refine ⟨y + c, ?_, ?_⟩
    · simpa [mem_closedBall, dist_eq_norm] using hy
    · dsimp only at he ⊢
      rw [inner_add_left, he, S_apply, support_apply]
  · rintro _ ⟨x, hx, rfl⟩
    have hm : x - c ∈ closedBall 0 a := by simpa [mem_closedBall, dist_eq_norm] using hx
    have h := hle ⟨x - c, hm, rfl⟩
    dsimp only at h
    rw [inner_sub_left, S_apply] at h
    exact sub_le_iff_le_add.mp h

/-- Reflection through c fixes the ball and reverses the displacement from c. -/
theorem centroid (ha : 0 < a) (c : Ambient n) :
    (⨍ x in closedBall c a, x ∂volume) = c := by
  let f := (closedBall c a).indicator (fun x => x - c)
  have he (x : Ambient n) : f (c + c - x) = -f x := by
    have hr : c + c - x - c = -(x - c) := by abel
    have hmem : c + c - x ∈ closedBall c a ↔ x ∈ closedBall c a := by
      simp only [mem_closedBall, dist_eq_norm, hr, norm_neg]
    by_cases h : x ∈ closedBall c a
    · simp [f, h, hmem.mpr h, hr]
    · simp [f, h, mt hmem.mp h]
  have h := integral_sub_left_eq_self f volume (c + c)
  simp only [he, integral_neg] at h
  have hz : (2 : ℝ) • (∫ x, f x ∂volume) = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h.symm
  have h₀ := (smul_eq_zero.mp hz).resolve_left two_ne_zero
  have hi : IntegrableOn (fun x => x) (closedBall c a) volume :=
    continuousOn_id.integrableOn_compact (isCompact_closedBall _ _)
  have hc : IntegrableOn (fun _ => c) (closedBall c a) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  unfold f at h₀
  rw [integral_indicator measurableSet_closedBall, integral_sub hi hc, sub_eq_zero,
    setIntegral_const] at h₀
  have hm : 0 < volume.real (closedBall c a) :=
    ENNReal.toReal_pos (measure_closedBall_pos volume c ha).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, h₀, inv_smul_smul₀ hm.ne']

theorem support_sub_centroid (ha : 0 < a) (c : Ambient n) (u : Sphere n) :
    support n (a, c) u - ⟪(⨍ x in closedBall c a, x ∂volume), (u : Ambient n)⟫ =
      support n (a, 0) u := by
  simp [centroid ha]

def density (n k : ℕ) (x : State n) : C(Sphere n, ℝ) := P n k x.1

/-- The density agrees with the principal radii of the translated support function. -/
theorem prescribed (k : ℕ) (ha : 0 < a) (c : Ambient n) :
    Spherical.Prescribed k (support n (a, c)) (density n k (a, c)) := by
  have h : Spherical.Prescribed k (fun _ : Sphere n => a) (density n k (a, c)) :=
    (Spherical.round_equation_iff ha).mpr fun u => P_apply n k a u
  have he : ⇑(support n (a, c)) = fun u : Sphere n => a - ⟪-c, u.val⟫ := by
    funext u
    simp
  rw [he]
  exact h.translate (-c)

theorem pairing_const (x : State n) (d : ℝ) :
    pairing (area n) (support n x) (fun _ => d) = (area n).real univ * (x.1 * d) := by
  have h := moment_pairing (area n) continuous_subtypeVal continuous_const (moment_zero n d) x.2
  have hi : Continuous (fun u : Sphere n => ⟪x.2, (u : Ambient n)⟫ * d) :=
    (continuous_const.inner continuous_subtypeVal).mul continuous_const
  unfold pairing at h ⊢
  simp only [support_apply, add_mul]
  rw [integral_add (integrable_const _) (integrable_cont _ hi), h, add_zero, integral_const,
    smul_eq_mul]

theorem symmetric (n : ℕ) (d : ℝ) :
    SymmetricVariation (area n) (support n)
      ((ContinuousLinearMap.toSpanSingleton ℝ (S n d)).comp
      (ContinuousLinearMap.fst ℝ ℝ (Ambient n))) := by
  intro x y
  change pairing (area n) (support n x) (fun _ => y.1 * d) =
    pairing (area n) (support n y) (fun _ => x.1 * d)
  rw [pairing_const, pairing_const, mul_left_comm x.1]

/-- The state before translation has center c, while the centered state has center zero. -/
theorem translatedFlow (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b)
    (c : Ambient n) :
    TranslatedFlow (area n) k (fun _ => b) (support n) (density n k)
      (fun _ => (a, c)) (fun _ => (a, 0)) where
  flow := by
    intro t _
    refine ⟨P_positive hkn ha, ⟨0, hasDerivAt_const _ _, fun u => ?_⟩,
      (fun r _ => P_scale n k a r), ?_⟩
    · rw [map_zero, zero_apply]
      exact (round_stationary (area n) hk hkn ha hb u).symm
    · exact ⟨_, (P_deriv n k a).hasFDerivAt.comp (a, c)
        (ContinuousLinearMap.fst ℝ ℝ (Ambient n)).hasFDerivAt, symmetric n _⟩
  translation := by intros; simp [density]
  moment := by intros; rw [pairing_const]; simp

/-- Width in a fixed direction, as a continuous linear observable. -/
def width (u : Sphere n) : C(Sphere n, ℝ) →L[ℝ] ℝ :=
  ContinuousMap.evalCLM ℝ u + ContinuousMap.evalCLM ℝ (-u)

theorem width_support (u : Sphere n) (x : State n) : width u (support n x) = 2 * x.1 := by
  simp [width, inner_neg_right, two_mul]
  rw [add_add_add_comm, add_neg_cancel, add_zero]

/-- Width is translation invariant and separates the centered balls in the compact set. -/
theorem convergence (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b)
    (c : Ambient n) :
    let x : State n := (a, c)
    let z : State n := (a, 0)
    Tendsto (fun _ : ℝ => z) atTop (𝓝 z) ∧
    pairing (area n) (support n z) (density n k z) =
      pairing (area n) (support n x) (density n k x) ∧
    ∀ u, density n k z u =
      (pairing (area n) (support n x) (density n k x) /
        pairing (area n) (support n z) (fun _ => b)) * b := by
  let K := Icc (a / 2) (2 * a) ×ˢ ({0} : Set (Ambient n))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hm : (a, (0 : Ambient n)) ∈ K := ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, rfl⟩
  have h₁ (x : State n) (hx : x ∈ K) : 0 < x.1 := (half_pos ha).trans_le hx.1.1
  have h₂ (x : State n) (hx : x ∈ K) : x.2 = 0 := hx.2
  have hpos (x : State n) (hx : x ∈ K) : Positive (support n x) :=
    ⟨(support n x).continuous, fun u => by simp [h₂ x hx, h₁ x hx]⟩
  have huniq : InjOn (density n k) K := fun x hx y hy he =>
    Prod.ext (P_injective hk hkn (h₁ x hx) (h₁ y hy) he) ((h₂ x hx).trans (h₂ y hy).symm)
  let u := Classical.arbitrary (Sphere n)
  have hsep : InjOn (width u ∘ support n) K := by
    intro x hx y hy he
    simp only [Function.comp_apply, width_support] at he
    exact Prod.ext (mul_left_cancel₀ two_ne_zero he) ((h₂ x hx).trans (h₂ y hy).symm)
  have hφ : Positive (fun _ : Sphere n => b) := ⟨continuous_const, fun _ => hb⟩
  obtain ⟨y, _, hlim, he, hp⟩ := convergence_of_compact_flow hk hφ
    (translatedFlow hk hkn ha hb c) hK (fun _ _ => hm)
    ((P_continuous n k).comp continuous_fst).continuousOn
    (fun x hx => P_positive hkn (h₁ x hx)) hpos huniq
    (width u) (width u).uniformContinuous hsep (fun _ _ => by rw [width_support, width_support])
  have hy : y = (a, (0 : Ambient n)) := tendsto_nhds_unique hlim tendsto_const_nhds
  subst y
  exact ⟨hlim, he, hp⟩

theorem strictData (n k : ℕ) (hb : 0 < b) :
    WeakLimit.StrictData (area n) k (fun _ => b) where
  smooth _ := contDiffAt_const
  positive _ := hb
  moment := moment_zero n b
  strict _ _ _ := ⟨_, Real.rpow_pos_of_pos hb _, Spherical.radius_constant _⟩

def ballSupport (n : ℕ) (r : ℝ) (hr : 0 < r) : WeakLimit.Support (Ambient n) n where
  s _ := r
  smooth _ := contDiffAt_const
  positive _ := hr
  radii _ _ := r
  ordered _ := monotone_const
  principal u := (Spherical.principal_constant u hr).2

/-- The compact family consists of centered balls with radii in [a/2, 2a].
The lower cutoff extends the support map to states outside the compact family. -/
def compactFlow (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) (c : Ambient n) :
    Spherical.CompactFlow (State n) k (fun _ : Ambient n => b) where
  S := support n
  P := density n k
  x _ := (a, c)
  z _ := (a, 0)
  motion := (translatedFlow hk hkn ha hb c).flow
  translate := by
    intro t ht
    refine ⟨-c, ?_⟩
    ext u
    change ⟪-c, u.val⟫ = (a + ⟪(0 : Ambient n), u.val⟫) - (a + ⟪c, u.val⟫)
    simp
  invariant := by
    rintro y w ⟨d, he⟩
    let u := Classical.arbitrary (Sphere n)
    have h := congrArg (width u) he
    have hz : width u (Spherical.linear n d) = 0 := by
      change ⟪d, u.val⟫ + ⟪d, (-u).val⟫ = 0
      simp
    rw [hz, map_sub, width_support, width_support] at h
    exact congrArg (P n k) (mul_left_cancel₀ two_ne_zero (sub_eq_zero.mp h.symm))
  K := Icc (a / 2) (2 * a) ×ˢ ({0} : Set (Ambient n))
  compact := isCompact_Icc.prod isCompact_singleton
  mem _ _ := ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, rfl⟩
  continuous := ((P_continuous n k).comp continuous_fst).continuousOn
  unique := by
    intro y hy w hw he
    exact Prod.ext (P_injective hk hkn ((half_pos ha).trans_le hy.1.1)
      ((half_pos ha).trans_le hw.1.1) he)
      ((show y.2 = 0 from hy.2).trans (show w.2 = 0 from hw.2).symm)
  B y := ballSupport n (max (a / 2) y.1) ((half_pos ha).trans_le (le_max_left _ _))
  values := by
    intro y hy u
    change y.1 + ⟪y.2, u.val⟫ = max (a / 2) y.1
    rw [show y.2 = 0 from hy.2, inner_zero_left, add_zero, max_eq_right hy.1.1]
  density := by
    intro y hy u
    change pk k (fun _ : Fin n => y.1) = pk k (fun _ : Fin n => max (a / 2) y.1)
    rw [max_eq_right hy.1.1]
  strict _ _ _ _ := (half_pos ha).trans_le (le_max_left _ _)

/-- The normalized limiting radius for constant data solves (1.1) in the sense
of the spherical Hessian, independently of the initial center. -/
theorem prescribed_limit (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b)
    (c : Ambient n) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧ B.Solves k (fun _ => b) ∧
      ∀ u : Sphere n, B.s u.val = (((n.choose k : ℝ) * a ^ k / b) ^ (-(1 : ℝ) / k)) * a := by
  let F := compactFlow hk hkn ha hb c
  obtain ⟨y, _, hlim, γ, _, _, he, B, hs, hsol, hscale⟩ :=
    F.limit hk hkn (strictData n k hb)
  have hy : y = (a, (0 : Ambient n)) := tendsto_nhds_unique hlim tendsto_const_nhds
  subst y
  let u := Classical.arbitrary (Sphere n)
  have hγ : γ = (n.choose k : ℝ) * a ^ k / b :=
    (eq_div_iff hb.ne').mpr ((he u).symm.trans (P_apply n k a u))
  refine ⟨B, hs, hsol, fun v => ?_⟩
  rw [hscale, hγ]
  change _ * (a + ⟪(0 : Ambient n), v.val⟫) = _
  rw [inner_zero_left, add_zero]

/-- For every initial center, the support functions converge smoothly after
translation to the centroid. A single dilation solves (1.1). -/
theorem smooth_limit (hk : 0 < k) (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b)
    (c : Ambient n) :
    let F := compactFlow hk hkn ha hb c
    (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F.B (F.z t)).s)
      (iteratedFDeriv ℝ m (F.B (a, 0)).s) atTop (sphere (0 : Ambient n) 1)) ∧
    ∃ γ : ℝ, 0 < γ ∧ Spherical.Prescribed k (F.S (a, 0)) (fun _ => γ * b) ∧
      Spherical.Prescribed k (fun u => γ ^ (-(1 : ℝ) / k) * F.S (a, 0) u) (fun _ => b) := by
  let F := compactFlow hk hkn ha hb c
  have hreg (m : ℕ) : ContinuousOn
      (fun p : State n × Ambient n => iteratedFDeriv ℝ m (F.B p.1).s p.2)
      (F.K ×ˢ sphere (0 : Ambient n) 1) := by
    change ContinuousOn (fun p : State n × Ambient n =>
      iteratedFDeriv ℝ m (fun _ : Ambient n => max (a / 2) p.1.1) p.2) _
    cases m with
    | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (LinearIsometryEquiv.continuous _ |>.comp
        (continuous_const.max continuous_fst.fst)).continuousOn
    | succ m =>
      simp only [iteratedFDeriv_succ_const]
      exact continuousOn_const
  obtain ⟨y, _, hlim, hreg', hsol⟩ := F.smooth_limit hk hkn (strictData n k hb) hreg
  have hy : y = (a, (0 : Ambient n)) := tendsto_nhds_unique hlim tendsto_const_nhds
  subst y
  exact ⟨hreg', hsol⟩

end Translations

end ChristoffelMinkowski.Round
