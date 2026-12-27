module

public import ChristoffelMinkowski.SmoothAreaC2
public import ChristoffelMinkowski.QuermassSteiner

/-!
# Principal radii and area measures in Section 1

In the first variation of $W_i$, the measure $S_i$ is the mixed area
measure of $k=n-i$ copies of the given body and $i$ copies of the unit
ball. Its density relative to
spherical area is $p_k/\binom{n}{k}$, since the elementary symmetric
polynomial $p_k$ in (1.1) is the sum of the products of $k$ distinct
principal radii. Multiplying the measure by $\binom{n}{k}$ gives the
density $p_k$ used for the prescription.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal

namespace ChristoffelMinkowski.Introduction

open Spherical ConvexBody

variable {n k : ℕ}

variable {K : ConvexBody (Ambient n)} {p : Directions n → ℝ}

/-- The regular prescription yields the area measure, also when the
origin lies outside the body. The support function need only be $C^2$
away from zero. Positivity of its radii is part of `Prescribed`. -/
theorem areaMeasure_of_prescribed (hkn : k ≤ n)
    (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ)
    (hp : Prescribed k (fun u => K.innerSupportFun u.val) p) :
    areaMeasure k K = (area n).withDensity
      (fun u => ENNReal.ofReal (p u / (n.choose k : ℝ))) := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have h := Area.isC2Plus_of_prescribed hK hp
  rw [Area.area_eq h, hp.density_unique (Area.prescribed h hkn)]
  simp only [mul_div_cancel_left₀ _ hc.ne']

/-- For $C^2_+$ bodies and continuous data, the prescribed measure and
the pointwise support equation (1.1) are equivalent. -/
theorem prescribed_iff_areaMeasure (hkn : k ≤ n) (hK : K.IsC2Plus) (hp : Continuous p) :
    Prescribed k (fun u => K.innerSupportFun u.val) p ↔
      areaMeasure k K = (area n).withDensity
        (fun u => ENNReal.ofReal (p u / (n.choose k : ℝ))) := by
  refine ⟨areaMeasure_of_prescribed hkn (isC2Plus_iff.mp hK).1, fun h => ?_⟩
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hd := Area.continuous_density hK k
  have hf : Continuous (fun u => ENNReal.ofReal (Area.density k K u)) :=
    ENNReal.continuous_ofReal.comp hd
  have hg : Continuous (fun u => ENNReal.ofReal (p u / (n.choose k : ℝ))) :=
    ENNReal.continuous_ofReal.comp (hp.div_const _)
  have hi : ∫⁻ u, ENNReal.ofReal (Area.density k K u) ∂area n ≠ ⊤ := by
    have hm := measure_ne_top (areaMeasure k K) Set.univ
    rwa [Area.area_eq hK, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm
  rw [Area.area_eq hK, withDensity_eq_iff hf.aemeasurable hg.aemeasurable hi,
    hf.ae_eq_iff_eq _ hg] at h
  have he : p = fun u => (n.choose k : ℝ) * Area.density k K u := by
    funext u
    have hdpos := Area.density_pos hK hkn u
    have heq : ENNReal.ofReal (Area.density k K u) = ENNReal.ofReal (p u / (n.choose k : ℝ)) :=
      congrFun h u
    have hp' := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hdpos).trans_eq heq)
    rw [(ENNReal.ofReal_eq_ofReal_iff hdpos.le hp'.le).mp heq, mul_div_cancel₀ _ hc.ne']
  rw [he]
  exact Area.prescribed hK hkn

/-- In the indexing of Section 1 the area measure $S_i$ represents the
unnormalized density $p_{n-i}$ after multiplication by $\binom{n}{i}$. -/
theorem areaMeasure_scaled_of_prescribed {i : ℕ} (hi : i ≤ n)
    (hK : ContDiffOn ℝ 2 K.innerSupportFun {0}ᶜ)
    (hp : Prescribed (n-i) (fun u => K.innerSupportFun u.val) p) :
    (n.choose i : ℝ≥0∞) • areaMeasure (n-i) K =
      (area n).withDensity (fun u => ENNReal.ofReal (p u)) := by
  have hc : 0 < (n.choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
  rw [areaMeasure_of_prescribed (Nat.sub_le n i) hK hp, Nat.choose_symm hi,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  congr 1
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc.le,
    mul_div_cancel₀ _ hc.ne']

variable (B : WeakLimit.Support (Ambient n) n)

private theorem prescribed_supportBody (hs : B.Strict) (k : ℕ) :
    Prescribed k (fun u => (supportBody B).innerSupportFun u.val)
      (fun u => pk k (B.radii u)) := by
  rw [funext (supportBody_sphere B hs)]
  exact fun u => ⟨_, ⟨hs u, B.principal u⟩, rfl⟩

/-- The area measure with $k$ copies of the body has Steiner-normalized
density $p_k/\binom{n}{k}$. -/
theorem areaMeasure_eq_withDensity (hs : B.Strict) (hkn : k ≤ n) :
    areaMeasure k (supportBody B) = (area n).withDensity
      (fun u => ENNReal.ofReal (pk k (B.radii u) / (n.choose k : ℝ))) :=
  areaMeasure_of_prescribed hkn (isC2Plus_iff.mp (supportBody_isC2Plus B hs)).1
    (prescribed_supportBody B hs k)

/-- The regular prescription in the notation of the flow. -/
theorem solves_iff_areaMeasure (hs : B.Strict) (hkn : k ≤ n) {φ : Ambient n → ℝ}
    (hφ : Continuous fun u : Directions n => φ u.val) :
    B.Solves k φ ↔ areaMeasure k (supportBody B) = (area n).withDensity
      (fun u => ENNReal.ofReal (φ u.val / (n.choose k : ℝ))) := by
  rw [← prescribed_iff_areaMeasure hkn (supportBody_isC2Plus B hs) hφ]
  have h := prescribed_supportBody B hs k
  exact ⟨fun hφ => funext hφ ▸ h, fun h' => congrFun (h.density_unique h')⟩

/-- The formula only depends on the support function up to translation. -/
theorem areaMeasure_eq_withDensity_of_support (hs : B.Strict) (hkn : k ≤ n)
    {K : ConvexBody (Ambient n)} {c : Ambient n}
    (hK : ∀ u : Directions n, K.innerSupportFun u.val = B.s u.val + ⟪c, u.val⟫) :
    areaMeasure k K = (area n).withDensity
      (fun u => ENNReal.ofReal (pk k (B.radii u) / (n.choose k : ℝ))) := by
  have h : K = c +ᵥ supportBody B := by
    refine eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u => ?_
    rw [hK u, innerSupportFun_vadd, supportBody_sphere B hs, add_comm]
  rw [h, areaMeasure_vadd, areaMeasure_eq_withDensity B hs hkn]

/-- With the unnormalized elementary symmetric polynomial in (1.1), the
corresponding measure is $\binom{n}{k}$ times the area measure. -/
theorem areaMeasure_scaled (hs : B.Strict) (hkn : k ≤ n) :
    (n.choose k : ℝ≥0∞) • areaMeasure k (supportBody B) =
      (area n).withDensity (fun u => ENNReal.ofReal (pk k (B.radii u))) := by
  have h := areaMeasure_scaled_of_prescribed (Nat.sub_le n k)
    (isC2Plus_iff.mp (supportBody_isC2Plus B hs)).1 (prescribed_supportBody B hs (n-(n-k)))
  simpa only [Nat.sub_sub_self hkn, Nat.choose_symm hkn] using h

theorem integral_areaMeasure (hs : B.Strict) (hkn : k ≤ n) (f : Directions n → ℝ) :
    ∫ u, f u ∂areaMeasure k (supportBody B) =
      ∫ u, f u * (pk k (B.radii u) / (n.choose k : ℝ)) ∂area n := by
  have h := integral_mixedAreaMeasure_eq_integral_of_isC2Plus (Nat.succ_pos n)
    (Area.smooth_tuple (supportBody_isC2Plus B hs) k) f
  rw [areaMeasure_def]
  refine h.trans (integral_congr_ae (ae_of_all _ fun u => congrArg (f u * ·) ?_))
  exact Area.density_eq hkn u (Newton.basis B u) (B.radii u)
    (by rw [supportBody_hessian B hs]; exact B.dGauss_eigen u)

/-- The smooth form of the representation of the mixed quermassintegral
in Section 1, with the index $i$ of the paper. -/
theorem mixed_quermass_supportBody {i : ℕ} (hs : B.Strict) (hi : i ≤ n)
    (L : ConvexBody (Ambient n)) :
    mixedQuermassintegral i (supportBody B) L = ((n : ℝ) + 1)⁻¹ *
      ∫ u : Directions n, L.innerSupportFun u.val *
        (pk (n-i) (B.radii u) / (n.choose i : ℝ)) ∂area n := by
  rw [mixed_quermass_integral _ _ hi, integral_areaMeasure B hs (Nat.sub_le n i),
    Nat.choose_symm hi]

end ChristoffelMinkowski.Introduction
