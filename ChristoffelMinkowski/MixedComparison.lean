module

public import ChristoffelMinkowski.NewtonData
public import ChristoffelMinkowski.Estimates
public import ChristoffelMinkowski.CentroidInclusion

/-!
# Mixed volume comparisons in Lemmas 4.2 and 4.3

We prove the comparisons with balls cited from [Sch13, (5.25)] for the
unnormalized elementary symmetric polynomials.
On the segment from a ball of radius a to the given body the principal
directions remain unchanged. The radii vary affinely. We differentiate the
integral of each elementary symmetric polynomial along this segment and
use the Minkowski identity from the divergence-free Newton tensor. Its
first variation has the sign of the support difference, provided the
two supports are ordered.
-/

public section
noncomputable section

open MeasureTheory Set Filter Metric Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Homotopy
variable {n j k : ℕ}

namespace BallComparison

variable (B : WeakLimit.Support (Ambient n) n) (a : ℝ)

/-- The principal radii along the segment from a ball of radius a. -/
def radii (t : ℝ) (u : Directions n) : Fin n → ℝ :=
  a • (1 : Fin n → ℝ) + t • (B.radii u - a • (1 : Fin n → ℝ))

theorem radii_apply (t : ℝ) (u : Directions n) (i : Fin n) :
    radii B a t u i = (1 - t) * a + t * B.radii u i := by
  simp [radii]
  ring

private lemma radius_affine {s : Directions n → ℝ} {u v : Directions n}
    {ho : ⟪u.val, v.val⟫ = 0} {r : ℝ} (t : ℝ) (hr : HasRadius u v ho s r) :
    HasRadius u v ho (fun w => (1 - t) * a + t * s w) ((1 - t) * a + t * r) := by
  obtain ⟨d, hd, he⟩ := radius_scale t hr
  refine ⟨d, ?_, he.congr_deriv (by ring)⟩
  filter_upwards [hd] with z hz
  exact hz.const_add _

/-- Adding a constant to the support function preserves the principal
directions. The endpoint t = 0 is excluded so a may be zero. -/
def segment (ha : 0 ≤ a) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    WeakLimit.Support (Ambient n) n where
  s w := (1 - t) * a + t * B.s w
  smooth u := contDiffAt_const.add (contDiffAt_const.mul (B.smooth u))
  positive u := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha)
    (mul_pos ht.1 (B.positive u))
  radii := radii B a t
  ordered u i l hil := by
    rw [radii_apply, radii_apply]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (B.ordered u hil) ht.1.le)
  principal u := by
    obtain ⟨e, he⟩ := B.principal u
    refine ⟨e, fun v ho => ?_⟩
    have H := radius_affine a t (he v ho)
    have ht' : ‖WeakLimit.tangent u v ho‖ = 1 := norm_eq_of_mem_sphere v
    simp only [radii_apply, add_mul, Finset.sum_add_distrib, mul_assoc t, ← Finset.mul_sum,
      e.sum_sq_inner_right, ht', one_pow, mul_one]
    exact H

theorem radii_nonneg (hB : ∀ u i, 0 ≤ B.radii u i) (ha : 0 ≤ a)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (u : Directions n) (i : Fin n) :
    0 ≤ radii B a t u i := by
  rw [radii_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha) (mul_nonneg ht.1 (hB u i))

theorem continuous_radii : Continuous (radii B a).uncurry := by
  have hr := B.continuous_radii
  unfold radii Function.uncurry
  exact continuous_const.add (continuous_fst.smul ((hr.comp continuous_snd).sub continuous_const))

private lemma euler (k : ℕ) (r : Fin n → ℝ) :
    fderiv ℝ (pk k) r r = (k : ℝ) * pk k r := by
  have ha : HasDerivAt (fun a : ℝ => a • r) r 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const r
  have hd : HasFDerivAt (pk k) (fderiv ℝ (pk k) r) ((1 : ℝ) • r) := by
    rw [one_smul]
    exact (differentiable_pk k r).hasFDerivAt
  have hp : HasDerivAt (fun a : ℝ => a ^ k * pk k r) (k * pk k r) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).pow k).mul_const (pk k r)
  exact ((hd.comp_hasDerivAt 1 ha).congr_of_eventuallyEq
    (Eventually.of_forall fun a => (pk_scale k a r).symm)).unique hp

def density (k : ℕ) (t : ℝ) (u : Directions n) := pk k (radii B a t u)

private def D (k : ℕ) (t : ℝ) (u : Directions n) :=
  fderiv ℝ (pk k) (radii B a t u) (B.radii u - a • (1 : Fin n → ℝ))

private theorem trace_formula (j : ℕ) (t : ℝ) (u : Directions n) :
    t * D B a (j + 1) t u =
      ((j : ℝ) + 1) * density B a (j+1) t u -
        a * (((n : ℝ) - j) * density B a j t u) := by
  have h : t • (B.radii u - a • (1 : Fin n → ℝ)) = radii B a t u - a • (1 : Fin n → ℝ) :=
    (add_sub_cancel_left _ _).symm
  rw [D, ← smul_eq_mul, ← map_smul, h, map_sub, euler, map_smul, pk_derivative_one,
    smul_eq_mul, Nat.cast_add, Nat.cast_one]
  rfl

theorem continuous_density (k : ℕ) : Continuous (density B a k).uncurry :=
  (continuous_pk k).comp (continuous_radii B a)

private theorem deriv_integral (k : ℕ) (t : ℝ) :
    HasDerivAt (fun r => ∫ u, density B a k r u ∂area n)
      (∫ u, D B a k t u ∂area n) t := by
  have hD : Continuous (D B a k).uncurry :=
    (((contDiff_pk k).continuous_fderiv (by simp)).comp (continuous_radii B a)).clm_apply
      ((B.continuous_radii.comp continuous_snd).sub continuous_const)
  have hc (z) : Continuous (density B a k z) :=
    (continuous_density B a k).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod isCompact_univ).exists_bound_of_continuousOn
    hD.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := area n) (F := density B a k)
    (F' := D B a k) (bound := fun _ => M) (closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun z => (hc z).aestronglyMeasurable) (integrable_cont _ (hc t))
    ?_ ?_ (integrable_const _) ?_).2
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun u z hz => hM (z, u) ⟨hz, mem_univ _⟩
  · refine Eventually.of_forall fun u z _ => ?_
    have hr : HasDerivAt (fun s => radii B a s u) (B.radii u - a • (1 : Fin n → ℝ)) z := by
      simpa only [one_smul] using! (((hasDerivAt_id' z).smul_const
        (B.radii u - a • (1 : Fin n → ℝ))).const_add (a • (1 : Fin n → ℝ)))
    exact (differentiable_pk k (radii B a z u)).hasFDerivAt.comp_hasDerivAt z hr

/-- First variation of the total area measure of degree j + 1 on a support segment.
The coefficient n − j is the trace factor for the unnormalized polynomial. -/
theorem first_variation (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (ha : 0 ≤ a) (hj : j < n) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (fun z => ∫ u, density B a (j+1) z u ∂area n)
      (((n : ℝ) - j) * ∫ u, (B.s u.val - a) * density B a j t u ∂area n) t := by
  let S := segment B a ha ht
  have hr : ∀ u i, 0 ≤ S.radii u i := radii_nonneg B a hB ha (Ioc_subset_Icc_self ht)
  let A := fun u : Directions n => (B.s u.val - a) * density B a j t u
  let H := fun u : Directions n => S.s u.val * density B a j t u
  have hM : ((n : ℝ) - j) * (∫ u, H u ∂area n) =
      ((j : ℝ) + 1) * (∫ u, density B a (j+1) t u ∂area n) :=
    GuanMa.minkowski_of_newton hN S hr j hj
  have hs : Continuous (fun u : Directions n => B.s u.val) := continuous_iff_continuousAt.mpr
    fun u => (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hp (i) : Continuous (density B a i t) :=
    (continuous_density B a i).comp (continuous_const.prodMk continuous_id)
  have hc : Continuous H :=
    (continuous_const.add (continuous_const.mul hs)).mul (hp j)
  have hA : Continuous A := (hs.sub continuous_const).mul (hp j)
  have hE (u) : t * D B a (j+1) t u =
      ((j : ℝ) + 1) * density B a (j+1) t u - ((n : ℝ) - j) * H u +
        t * (((n : ℝ) - j) * A u) := by
    rw [trace_formula]
    simp only [H, A, S, segment]
    ring
  refine (deriv_integral B a (j+1) t).congr_deriv ?_
  apply mul_left_cancel₀ ht.1.ne'
  rw [← integral_const_mul]
  simp_rw [hE]
  have hi : Integrable (fun u => ((j : ℝ) + 1) * density B a (j+1) t u) (area n) :=
    integrable_cont _ (continuous_const.mul (hp (j + 1)))
  have hi' : Integrable (fun u => ((n : ℝ) - j) * H u) (area n) :=
    integrable_cont _ (continuous_const.mul hc)
  have hi'' : Integrable (fun u => t * (((n : ℝ) - j) * A u)) (area n) :=
    integrable_cont _ (continuous_const.mul (continuous_const.mul hA))
  have hi₀ : Integrable (fun u => ((j : ℝ) + 1) * density B a (j+1) t u -
      ((n : ℝ) - j) * H u) (area n) := hi.sub hi'
  rw [integral_add hi₀ hi'', integral_sub hi hi',
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hM, sub_self, zero_add]

/-- The mean value formula compares the total area measure with its value on
the ball. The integral on the right is taken at an intermediate support. -/
theorem mean_value (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (ha : 0 ≤ a) (hj : j < n) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      (∫ u, pk (j+1) (B.radii u) ∂area n) - (area n).real univ * (n.choose (j+1) : ℝ) * a^(j+1) =
        ((n : ℝ) - j) * ∫ u, (B.s u.val - a) * density B a j t u ∂area n := by
  let F := fun t => ∫ u, density B a (j+1) t u ∂area n
  let f := fun t => ((n : ℝ) - j) * ∫ u, (B.s u.val - a) * density B a j t u ∂area n
  have hc : Continuous F := continuous_iff_continuousAt.mpr
    fun t => (deriv_integral B a (j+1) t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F f zero_lt_one hc.continuousOn
    (fun _ hz => first_variation B a hN hB ha hj (Ioo_subset_Ioc_self hz))
  have h1 : F 1 = ∫ u, pk (j+1) (B.radii u) ∂area n := by
    simp [F, density, radii]
  have h0 : F 0 = (area n).real univ * (n.choose (j+1) : ℝ) * a^(j+1) := by
    have H (u) : radii B a 0 u = fun _ => a := by ext; simp [radii_apply]
    simp only [F, density, H, pk_const, integral_const, smul_eq_mul, mul_assoc]
  refine ⟨t, ht, ?_⟩
  rw [h1, h0, sub_zero, div_one] at he
  exact he.symm

theorem nonneg (hB : ∀ u i, 0 ≤ B.radii u i) (ha : 0 ≤ a) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (j : ℕ) (u : Directions n) : 0 ≤ density B a j t u := by
  unfold density pk
  exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun i _ => radii_nonneg B a hB ha ht u i

end BallComparison

variable {B : WeakLimit.Support (Ambient n) n} {K : Set (Ambient n)}
    {s : Directions n → ℝ} {a b : ℝ}

theorem integral_pk_of_lower (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (hj : j ≤ n) (ha : 0 ≤ a) (hs : ∀ u : Directions n, a ≤ B.s u.val) :
    (area n).real univ * (n.choose j : ℝ) * a^j ≤ ∫ u, pk j (B.radii u) ∂area n := by
  cases j with
  | zero => simp
  | succ l =>
    obtain ⟨t, ht, he⟩ := BallComparison.mean_value B a hN hB ha (j := l) hj
    rw [← sub_nonneg, he]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show l ≤ n by omega)))
      (integral_nonneg fun u => mul_nonneg (sub_nonneg.mpr (hs u))
        (BallComparison.nonneg B a hB ha (Ioo_subset_Icc_self ht) l u))

theorem integral_pk_of_upper (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (hj : j ≤ n) (hb : 0 ≤ b) (hs : ∀ u : Directions n, B.s u.val ≤ b) :
    (∫ u, pk j (B.radii u) ∂area n) ≤ (area n).real univ * (n.choose j : ℝ) * b^j := by
  cases j with
  | zero => simp
  | succ l =>
    obtain ⟨t, ht, he⟩ := BallComparison.mean_value B b hN hB hb (j := l) hj
    rw [← sub_nonpos, he]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast (show l ≤ n by omega)))
      (integral_nonpos fun u => mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hs u))
        (BallComparison.nonneg B b hB hb (Ioo_subset_Icc_self ht) l u))

/-- The extra support factor in the mixed integral is bounded by the outer radius. -/
theorem mixed_of_upper (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (hk : k ≤ n) (hb : 0 ≤ b) (hs : ∀ u : Directions n, B.s u.val ≤ b) :
    pairing (area n) (fun u => B.s u.val) (fun u => pk k (B.radii u)) ≤
      (area n).real univ * (n.choose k : ℝ) * b^(k+1) := by
  have hc : Continuous (fun u : Directions n => B.s u.val) := continuous_iff_continuousAt.mpr
    fun u => (B.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt
  have hp : Continuous (fun u => pk k (B.radii u)) := (continuous_pk k).comp B.continuous_radii
  calc
    _ ≤ ∫ u, b * pk k (B.radii u) ∂area n :=
      integral_mono (integrable_cont _ (hc.mul hp)) (integrable_cont _ (continuous_const.mul hp))
        (fun u => mul_le_mul_of_nonneg_right (hs u) (GuanMa.nonneg hB k u))
    _ = b * (∫ u, pk k (B.radii u) ∂area n) := integral_const_mul _ _
    _ ≤ b * ((area n).real univ * (n.choose k : ℝ) * b^k) :=
      mul_le_mul_of_nonneg_left (integral_pk_of_upper hN hB hk hb hs) hb
    _ = _ := by ring

/-- The inner and outer ball hypotheses of Lemma 4.3 follow for every degree. -/
theorem integral_pk_inner (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (hs : Support.IsSupport K (fun u => B.s u.val)) (hj : j ≤ n)
    (ha : 0 < a) (hin : closedBall 0 a ⊆ K) :
    (area n).real univ * (n.choose j : ℝ) * a^j ≤ ∫ u, pk j (B.radii u) ∂area n := by
  apply integral_pk_of_lower hN hB hj ha.le
  intro u
  have hx : a • u.val ∈ closedBall 0 a := by simp [norm_smul, abs_of_pos ha]
  simpa [real_inner_smul_left] using hs.inner_le (hin hx) u

private theorem le_outer (hs : Support.IsSupport K s) (hout : K ⊆ closedBall 0 b) :
    ∀ u, s u ≤ b := by
  intro u
  obtain ⟨x, hx, he⟩ := (hs u).1
  exact he.ge.trans ((real_inner_le_norm x u.val).trans (by simpa using mem_closedBall_zero_iff.mp (hout hx)))

theorem integral_pk_outer (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (hs : Support.IsSupport K (fun u => B.s u.val)) (hj : j ≤ n)
    (hb : 0 ≤ b) (hout : K ⊆ closedBall 0 b) :
    (∫ u, pk j (B.radii u) ∂area n) ≤ (area n).real univ * (n.choose j : ℝ) * b^j :=
  integral_pk_of_upper hN hB hj hb (le_outer hs hout)

theorem mixed_outer (hN : GuanMa.NewtonData n) (hB : ∀ u i, 0 ≤ B.radii u i)
    (hs : Support.IsSupport K (fun u => B.s u.val)) (hk : k ≤ n)
    (hb : 0 ≤ b) (hout : K ⊆ closedBall 0 b) :
    pairing (area n) (fun u => B.s u.val) (fun u => pk k (B.radii u)) ≤
      (area n).real univ * (n.choose k : ℝ) * b^(k+1) :=
  mixed_of_upper hN hB hk hb (le_outer hs hout)

end ChristoffelMinkowski.Spherical

namespace ChristoffelMinkowski.TranslatedFlow

open Spherical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {φ : Directions n → ℝ} {S : E →L[ℝ] C(Directions n, ℝ)}
    {P : E → C(Directions n, ℝ)} {x z : ℝ → E}
    {K : ℝ → Set (Ambient n)} {C ε : ℝ} {s p : ℝ → Directions n → ℝ}

/-- The smooth supports and the corresponding bodies translated to their
centroids. Only the width comparison remains as a geometric estimate. -/
structure CenteredBodies (n k : ℕ) (K : ℝ → Set (Ambient n))
    (s p : ℝ → Directions n → ℝ) (C : ℝ) where
  B : ℝ → WeakLimit.Support (Ambient n) n
  compact : ∀ t, 0 ≤ t → IsCompact (K t)
  convex : ∀ t, 0 ≤ t → Convex ℝ (K t)
  inside : ∀ t, 0 ≤ t → (interior (K t)).Nonempty
  center : ∀ t, 0 ≤ t → centroid (K t) = 0
  support : ∀ t, 0 ≤ t → Support.IsSupport (K t) (s t)
  values : ∀ t, 0 ≤ t → ∀ u, s t u = (B t).s u.val
  density : ∀ t, 0 ≤ t → ∀ u, p t u = pk k ((B t).radii u)
  strict : ∀ t, 0 ≤ t → (B t).Strict
  width_pos : 0 < C
  widths : ∀ t, 0 ≤ t → ∀ u v, Support.width (s t) u ≤ C * Support.width (s t) v

namespace CenteredBodies
variable (G : CenteredBodies n k K s p C)

theorem represents (t : ℝ) (ht : 0 ≤ t) :
    Support.IsSupport (K t) (fun u => (G.B t).s u.val) := by
  rw [← funext (G.values t ht)]
  exact G.support t ht

include G in
theorem comparison (hN : GuanMa.NewtonData n) (hkn : k ≤ n) : BodyComparison n k K s p C := by
  refine ⟨G.compact, G.support, ?_, G.width_pos, G.widths, ?_, ?_⟩
  · intro u
    rw [G.values 0 le_rfl]
    exact (G.B 0).positive u
  · intro t ht
    exact centroidInclusion (G.compact t ht) (G.convex t ht) (G.inside t ht)
      (G.center t ht) (G.support t ht)
  · intro t ht R hR hsub
    rw [funext (G.values t ht), funext (G.density t ht)]
    exact mixed_outer (B := G.B t) hN (fun u i => (G.strict t ht u i).le)
      (G.represents t ht) hkn hR hsub

end CenteredBodies

/-- Lemmas 4.2 and 4.3 with the centroid inclusion and all three polynomial
integral comparisons deduced from the geometry and the Newton tensor. -/
theorem support_multiplier_bounds_of_newton
    (h : TranslatedFlow (area n) k φ S P x z) (hk : 0 < k) (hkn : k ≤ n)
    (hφ : Positive φ) (hN : GuanMa.NewtonData n)
    (G : CenteredBodies n k K (fun t => S (z t)) (fun t => P (z t)) C)
    (hε : 0 < ε)
    (hpin : ∀ t, 0 ≤ t → ∀ u i, ε * (∑ j, ((G.B t).radii u j)⁻¹) ≤ ((G.B t).radii u i)⁻¹) :
    ∃ a b m M : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      closedBall 0 a ⊆ K t ∧ K t ⊆ closedBall 0 b ∧
      (∀ u, S (z t) u ∈ Icc a b) ∧ multiplier (area n) k (P (x t)) φ ∈ Icc m M := by
  refine h.support_multiplier_bounds hk hkn hφ (G.comparison hN hkn)
    (r := fun t => (G.B t).radii) (fun t _ => (G.B t).continuous_radii) ?_
    G.density hε hpin ?_ ?_
  · intro t ht u
    rw [funext (G.values t ht)]
    exact ⟨G.strict t ht u, (G.B t).principal u⟩
  · intro t ht j hj a ha hin
    exact integral_pk_inner (B := G.B t) hN (fun u i => (G.strict t ht u i).le)
      (G.represents t ht) (by omega) ha hin
  · intro t ht b hb hout
    exact integral_pk_outer (B := G.B t) hN (fun u i => (G.strict t ht u i).le)
      (G.represents t ht) hkn hb.le hout

end ChristoffelMinkowski.TranslatedFlow
