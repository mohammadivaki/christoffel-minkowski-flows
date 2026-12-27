module

public import ChristoffelMinkowski.StabilityScale

/-!
# Dissipation of the integral in (4.2)

Set q = μ⁻ᵏφ. The normal speed is q⁻¹ᐟᵏ − p⁻¹ᐟᵏ.
By (4.1) its integral against p vanishes. A comparison on a compact
interval of positive densities controls both the squared speed and the
squared difference of the densities by the negative derivative in (4.2).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

theorem power_compare (hc : 0 < c) (hb : b < 0) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {p q : ℝ}, p ∈ Icc c R → q ∈ Icc c R →
      (q-p)^2 + (q^b-p^b)^2 ≤ L * ((q^b-p^b)*(p-q)) := by
  let d := fun x : ℝ => b * x ^ (b-1)
  have hd (x) (hx : x ∈ Icc c R) : 0 < -d x :=
    neg_pos.mpr (mul_neg_of_neg_of_pos hb (Real.rpow_pos_of_pos (hc.trans_le hx.1) _))
  have hu : ContinuousOn d (Icc c R) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun _ hx => .inl (hc.trans_le hx.1).ne'))
  have hh : ContinuousOn (fun x => (1 + d x ^ 2) / -d x) (Icc c R) :=
    (continuousOn_const.add (hu.pow 2)).div hu.neg (fun x hx => (hd x hx).ne')
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  let L := max 1 K
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  have H (p q) (hp : p ∈ Icc c R) (hq : q ∈ Icc c R) (h : p < q) :
      (q-p)^2 + (q^b-p^b)^2 ≤ L * ((q^b-p^b)*(p-q)) := by
    have hh' (x) (hx : x ∈ Icc p q) :
        HasDerivAt (fun r : ℝ => r ^ b) (d x) x :=
      Real.hasDerivAt_rpow_const (.inl ((hc.trans_le hp.1).trans_le hx.1).ne')
    obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (fun r : ℝ => r ^ b) d h
      (fun r hr => (hh' r hr).continuousAt.continuousWithinAt)
      (fun r hr => hh' r (Ioo_subset_Icc_self hr))
    have hi : x ∈ Icc c R := ⟨hp.1.trans hx.1.le,hx.2.le.trans hq.2⟩
    have hm : 1 + d x ^ 2 ≤ L * -d x := by
      apply (div_le_iff₀ (hd _ hi)).mp
      exact (le_abs_self _).trans ((hK x hi).trans (le_max_right _ _))
    rw [← (eq_div_iff (sub_pos.mpr h).ne').mp hx']
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (q-p))]
  refine ⟨L,hL,fun {p q} hp hq => ?_⟩
  rcases lt_trichotomy p q with h|rfl|h
  · exact H p q hp hq h
  · simp
  · linarith only [H q p hq hp h]

theorem dissipate (hk : 0 < k) (hc : 0 < c) (R : ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ {B D : Body n} {f : Directions n → ℝ} {a : ℝ}, Positive f →
      Bounded k c R B → Bounded k c R D →
      P k D = (fun u => a * f u) →
      (∀ u, P k D u ^ (-(1:ℝ)/k) = multiplier (area n) k (P k B) f * f u ^ (-(1:ℝ)/k)) →
      err k B D + sq (speed (area n) k (P k B) f) ≤ L * (a * -rate (area n) k (P k B) f) := by
  have hb : -(1:ℝ) / k < 0 := div_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hk)
  obtain ⟨L,hL,h⟩ := power_compare hc hb R
  refine ⟨L,hL,?_⟩
  intro B D f a hf hB hD he hp
  have := directions_nonempty n
  let s := speed (area n) k (P k B) f
  have hpos : Positive (P k B) := ⟨P_cont _ _,fun u => hc.trans_le (hB.density u).1⟩
  have hs : Continuous s := speed_continuous _ _ hpos hf
  have hi : Integrable (fun u => diff k B D u ^ 2) (area n) :=
    integrable_cont _ ((diff_cont k B D).pow 2)
  have hj : Integrable (fun u => s u ^ 2) (area n) := integrable_cont _ (hs.pow 2)
  have hv (A : Body n) : Integrable (fun u => s u * P k A u) (area n) :=
    integrable_cont _ (hs.mul (P_cont k A))
  have hw : Integrable (fun u => s u * P k B u - s u * P k D u) (area n) :=
    (hv B).sub (hv D)
  have ha (u) : diff k B D u ^ 2 + s u ^ 2 ≤ L * (s u * P k B u - s u * P k D u) := by
    have h₀ := h (hB.density u) (hD.density u)
    rw [hp u,mul_sub (multiplier _ _ _ _ * _ - _)] at h₀
    exact h₀
  have ht : (∫ u, diff k B D u ^ 2 + s u ^ 2 ∂area n) ≤
      ∫ u, L * (s u * P k B u - s u * P k D u) ∂area n :=
    integral_mono (hi.add hj) (hw.const_mul L) ha
  have h₁ : (∫ u, s u * P k B u ∂area n) = 0 := balance _ hk hpos hf
  have h₂ : (∫ u, s u * P k D u ∂area n) = a * rate (area n) k (P k B) f := by
    rw [he]; exact pairing_scale _ _ _ _
  rw [integral_add hi hj,integral_const_mul,integral_sub (hv B) (hv D),h₁,h₂,zero_sub,←mul_neg] at ht
  exact ht

end ChristoffelMinkowski.Spherical.Stability
