module

public import ChristoffelMinkowski.CurvatureEstimates
public import ChristoffelMinkowski.Evolution
public import ChristoffelMinkowski.SupportData
import Mathlib.Tactic.LinearCombination

/-!
# The maximum of the quotient in Lemma 5.2

At a maximum with value z, the function z(s − δ) − F has a minimum.
We apply the first and second derivative tests along each principal direction,
then substitute (2.1) and (2.2).
-/

@[expose] public section
noncomputable section

namespace ChristoffelMinkowski.Curvature

open Filter Topology Pinching Evolution
open scoped RealInnerProductSpace

theorem quotient_test {F q dF dq : ℝ → ℝ} {a b z : ℝ} (hq : ∀ t, 0 < q t)
    (hz : z = F 0 / q 0) (hm : ∀ t, F t / q t ≤ z)
    (hF : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (dF t) t)
    (hs : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt q (dq t) t)
    (hF' : HasDerivAt dF a 0) (hs' : HasDerivAt dq b 0) :
    dF 0 = z * dq 0 ∧ a ≤ z * b := by
  have hmin (t : ℝ) : z * q 0 - F 0 ≤ z * q t - F t := by
    rw [← (eq_div_iff (hq 0).ne').mp hz, sub_self]
    exact sub_nonneg.mpr ((div_le_iff₀ (hq t)).mp (hm t))
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => z * q r - F r)
      (z * dq t - dF t) t := by
    filter_upwards [hF, hs] with t hf h
    exact (h.const_mul z).sub hf
  have hl : IsLocalMin (fun r => z * q r - F r) 0 := Eventually.of_forall hmin
  exact ⟨(sub_eq_zero.mp (hl.hasDerivAt_eq_zero hd.self_of_nhds)).symm,
    sub_nonneg.mp (WeakLimit.second_nonneg hmin hd ((hs'.const_mul z).sub hF'))⟩

theorem quotient_algebra {D Q F μ f P g z q δ d LF Ls : ℝ}
    (hμ : 0 ≤ μ) (hf : 0 ≤ f) (hz : 0 ≤ z) (hq : 0 < q) (he : F = q * z)
    (ha : 0 ≤ D * f + Q) (hd : q * d ≤ LF - z * Ls)
    (hF : LF = D * F - μ * D * f - μ * Q - μ * g)
    (hs : Ls = D * (q + δ) - 2 * F + μ * (f - P)) :
    d ≤ -(δ / q) * D * z - μ / q * g + 2 * z^2 + μ / q^2 * F * P := by
  rw [hF, hs, he] at hd
  rw [he]
  have h : q * d ≤ -δ * D * z - μ * g + 2 * q * z^2 + μ * z * P := by
    linarith only [hd, mul_nonneg hμ ha, mul_nonneg (mul_nonneg hμ hz) hf]
  refine (le_div_iff₀' hq |>.mpr h).trans_eq ?_
  field_simp

variable {n k : ℕ} {A : Frame n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem traceSquare_eq
    (hd : ∀ i, A.dF i = fderiv ℝ (curvatureSpeed k) A.κ (Pi.single i 1)) :
    traceSquare A = fderiv ℝ (curvatureSpeed k) A.κ (fun i => (A.κ i)^2) := by
  have he : (∑ i, (A.κ i)^2 • (Pi.single i 1 : Fin n → ℝ)) = fun i => (A.κ i)^2 := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => arg 2; rw [← he]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hd, map_smul, smul_eq_mul, mul_comm]

theorem elliptic_diagonal (hkn : k ≤ n) (hκ : ∀ i, 0 < A.κ i)
    (hd : ∀ i, A.dF i = fderiv ℝ (curvatureSpeed k) A.κ (Pi.single i 1)) (i : Fin n) :
    0 ≤ A.dF i := by
  rw [hd, ← (fderiv ℝ (curvatureSpeed k) A.κ).map_zero]
  apply monotone_fderiv_curvatureSpeed hkn hκ
  intro j
  simp [Pi.single_apply]
  split <;> simp

theorem quotient_operator {z q dF ds d : ℝ} {B H : Fin n → Fin n → ℝ}
    (hell : ∀ i, 0 ≤ A.dF i) (hmax : ∀ i, B i i ≤ z * H i i)
    (hdt : dF = q * d + z * ds) : q * d ≤ L A dF B - z * L A ds H := by
  have he : (∑ i, A.dF i * B i i) ≤ z * (∑ i, A.dF i * H i i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hmax i) (hell i)).trans_eq (by ring)
  unfold L
  linarith only [he, hdt]

theorem anisotropy_nonneg (hell : ∀ i, 0 ≤ A.dF i) (ha : ∀ i, 0 ≤ A.f + A.q i) :
    0 ≤ traceSquare A * A.f + (∑ i, A.dF i * A.q i * (A.κ i)^2) := by
  rw [traceSquare, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  exact (mul_nonneg (mul_nonneg (hell i) (ha i)) (sq_nonneg (A.κ i))).trans_eq (by ring)

/-- Time derivative of Z at a spatial maximum. The input in each principal
direction is a curve along which the indicated components are the first
and second derivatives of F and s − δ. -/
theorem quotient_from_evolution {ε δ M D G t : ℝ} {x ν : ℝ → V} {F : ℝ → ℝ}
    {dt B b : Fin n → Fin n → ℝ} (N : Normal A V) (C : Covariant A)
    (hk : 0 < k) (hkn : k ≤ n) (hκ : ∀ i, 0 < A.κ i)
    (hε : 0 < ε) (hpin : ∀ i, ε * (∑ j, A.κ j) ≤ A.κ i)
    (hF : A.F = curvatureSpeed k A.κ)
    (hd : ∀ i, A.dF i = fderiv ℝ (curvatureSpeed k) A.κ (Pi.single i 1))
    (hμ : 0 ≤ A.μ) (hM : A.μ ≤ M) (hf : 0 ≤ A.f) (ha : ∀ i, 0 ≤ A.f + A.q i)
    (hδ : 0 < δ) (hs : 2 * δ ≤ ⟪x t, ν t⟫)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hx : ∀ i, |⟪x t, N.e i⟫| ≤ D) (hg : ∀ i, |N.grad i| ≤ G)
    (hv : Variation A dt B b) (hb : N.HessianRule b)
    (hn : ν t = N.ν) (hxt : HasDerivAt x ((A.μ * A.f - A.F) • N.ν) t)
    (hnt : HasDerivAt ν (-(∑ m, N.gradSpeed m • N.e m)) t)
    (hFt : HasDerivAt F (∑ i, A.dF i * dt i i) t) (hval : F t = A.F)
    (hmax : ∀ i, ∃ U Q dU dQ : ℝ → ℝ, (∀ r, 0 < Q r) ∧ U 0 = A.F ∧
      Q 0 = ⟪x t, ν t⟫ - δ ∧ (∀ r, U r / Q r ≤ U 0 / Q 0) ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt U (dU r) r) ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt Q (dQ r) r) ∧
      dU 0 = gradF A i ∧ dQ 0 = A.κ i * ⟪x t, N.e i⟫ ∧
      HasDerivAt dU (B i i) 0 ∧ HasDerivAt dQ (N.supportHessian (x t) i i) 0) :
    let Z := fun r => F r / (⟪x r, ν r⟫ - δ)
    ∃ d, HasDerivAt Z d t ∧ d ≤ -(δ^2 * ε) * Z t ^ 3 +
      (2 + 2 * M * (n * (D * G) * (ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)) * Z t ^ 2 := by
  intro Z
  let q := ⟪x t, ν t⟫ - δ
  have hq : δ ≤ q := by unfold q; linarith only [hs]
  have hqp : 0 < q := hδ.trans_le hq
  have hz : Z t = A.F / q := by simp only [Z, hval, q]
  have hzp : 0 ≤ Z t := hz.symm ▸ (div_pos (hF.symm ▸ curvatureSpeed_pos k hκ) hqp).le
  have he : A.F = q * Z t := by rw [hz, mul_div_cancel₀ _ hqp.ne']
  have htest (i) : gradF A i = Z t * ⟪x t, N.e i⟫ * A.κ i ∧
      B i i ≤ Z t * N.supportHessian (x t) i i := by
    obtain ⟨U, Q, dU, dQ, hQ, hu, hq', hm, hu', hq'', hdu, hdq, hu'', hq'''⟩ := hmax i
    have H := quotient_test hQ (show Z t = U 0 / Q 0 by rw [hu, hq']; exact hz)
      (by rw [hu, hq'] at hm; rwa [hz]) hu' hq'' hu'' hq'''
    rw [hdu, hdq] at H
    exact ⟨H.1.trans (by ring), H.2⟩
  let ds := deriv (fun r => ⟪x r, ν r⟫) t
  let dF := ∑ i, A.dF i * dt i i
  let d := (dF - Z t * ds) / q
  have hh : HasDerivAt (fun r => ⟪x r, ν r⟫) ds t :=
    (hxt.inner ℝ hnt).differentiableAt.hasDerivAt
  have hdt : dF = q * d + Z t * ds := by
    unfold d
    rw [mul_div_cancel₀ _ hqp.ne', sub_add_cancel]
  refine ⟨d, ?_, ?_⟩
  · apply (hFt.div (hh.sub_const δ) hqp.ne').congr_deriv
    change (dF * q - F t * ds) / q ^ 2 = d
    rw [hval, he, hdt]
    field_simp
    ring
  have hell := elliptic_diagonal hkn hκ hd
  have hop := quotient_operator hell (B := B) (H := N.supportHessian (x t))
    (fun i => (htest i).2) hdt
  have hL := N.support C (euler_of_curvatureSpeed A hk hkn hκ hF hd) hn hxt hnt
  rw [show ⟪x t, ν t⟫ = q + δ by simp [q]] at hL
  have hineq := quotient_algebra hμ hf hzp hqp he (anisotropy_nonneg hell ha) hop
    (N.curvature C hv hb rfl) hL
  rw [traceSquare_eq hd, hF] at hineq
  exact quotient_rate_of_pinching hk hkn hκ hε hpin hδ hq (by rw [hz, hF])
    hμ hM hD hG hx hg rfl (fun i => (htest i).1) hineq

end ChristoffelMinkowski.Curvature
