module

public import ChristoffelMinkowski.StabilityCompact

/-!
# An estimate for the difference from the limiting value in (4.2)

Dilate the limiting body D by a = γ⁻¹ᐟᵏ / μ. Then pₖ[aD] = μ⁻ᵏφ.
In the comparison of the mixed volumes, the dilation is removed using
the conservation law (4.1).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

variable {X : Type*} [TopologicalSpace X] {f : Directions n → ℝ} {γ : ℝ}

theorem compare_family [CompactSpace X] [Nonempty X] (hk : 0 < k) (hkn : k ≤ n)
    (hf : Positive f) (hg : 0 < γ) (hD : D.Strict)
    (hsol : P k D = fun u => γ * f u)
    (A : X → Body n) (ha : ∀ x, (A x).Strict)
    (hs : Continuous fun z : X × Directions n => support (A z.1) z.2)
    (hp : Continuous fun z : X × Directions n => P k (A z.1) z.2)
    (ht : Continuous fun z : X × Directions n => P 1 (A z.1) z.2) :
    ∃ C M : ℝ, 0 < C ∧ 0 < M ∧ ∀ x, mixed k (A x) (A x) = mixed k D D →
      pairing (area n) (support (A x)) f - pairing (area n) (support D) f ≤
        C * -rate (area n) k (P k (A x)) f ∧
      sq (speed (area n) k (P k (A x)) f) ≤ M * -rate (area n) k (P k (A x)) f := by
  have := directions_nonempty n
  let m := fun x => multiplier (area n) k (P k (A x)) f
  let s := fun x => factor k γ (m x)
  have hm (x) : 0 < m x := multiplier_pos _ _ (p := P k (A x))
    ⟨P_cont _ _,fun u => pk_pos hkn (ha x u)⟩ hf
  have hsc : Continuous s :=
    continuous_const.div (multiplier_cont hkn hf ha hp) (fun x => (hm x).ne')
  have hsp (x) : 0 < s x := factor_pos k hg (hm x)
  have hv : 0 < mixed k D D :=
    (Positive.mul (p := support D) (φ := P k D) ⟨support_cont D,D.positive⟩
      ⟨P_cont _ _,fun u => pk_pos hkn (hD u)⟩).integral_pos (area n)
  obtain ⟨c,R,hc,hR,hB⟩ := compact_bounds hk hkn A ha hs hp ht
  obtain ⟨d,S,hd,_,hF⟩ := dilation_bounds hk hkn hD hsc hsp
  obtain ⟨b,U,hb,hU,hs'⟩ := compact_range hsc hsp
  obtain ⟨N,hN,hn⟩ := deficit hk hkn (lt_min hc hd) (hR.trans_le (le_max_left R S)) hv hb
  obtain ⟨L,hL,hl⟩ := dissipate (n := n) hk (lt_min hc hd) (max R S)
  let M := L * (U^k*γ)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨N*M/γ,M,by positivity,hM,fun x he => ?_⟩
  let G := dilate D (s x) (hsp x)
  have h₀ := (hB x).enlarge (min_le_left c d) (le_max_left R S)
  have h₁ := (hF x).enlarge (min_le_right c d) (le_max_right R S)
  have heq : P k G = fun u => (s x ^ k * γ) * f u := by
    unfold G
    rw [P_dilate,hsol]
    exact funext fun u => (mul_assoc _ _ _).symm
  have hq (u) : P k G u ^ (-(1:ℝ)/k) = m x * f u ^ (-(1:ℝ)/k) := by
    rw [heq,Real.mul_rpow (mul_pos (pow_pos (hsp x) k) hg).le (hf.pos u).le]
    exact congrArg (· * f u ^ (-(1:ℝ)/k)) (factor_power hk hg (hm x))
  have hdiss := hl hf h₀ h₁ heq hq
  let r := -rate (area n) k (P k (A x)) f
  have hr : 0 ≤ r :=
    nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
      ((add_nonneg (err_nonneg _ _ _) (sq_nonneg' _)).trans hdiss) hL)
      (mul_pos (pow_pos (hsp x) k) hg)
  have hu : L * (s x^k * γ * r) ≤ M * r := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hsp x).le (hs' x).2 k) hg.le) hL.le) hr
  have H := hdiss.trans hu
  refine ⟨?_,(le_add_of_nonneg_left (err_nonneg _ _ _)).trans H⟩
  have h₃ := hn (hsp x) (hs' x).1 h₀ h₁ he rfl
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
    (sq_nonneg' _)).trans H) hN.le)
  unfold mixed at h₄
  rw [hsol,pairing_scale,pairing_scale] at h₄
  rw [div_mul_eq_mul_div,le_div_iff₀ hg]
  change _ ≤ N * M * r
  linarith only [h₄]

end ChristoffelMinkowski.Spherical.Stability
