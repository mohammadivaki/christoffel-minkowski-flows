module

public import ChristoffelMinkowski.ZhangKernelSpectrum
import Mathlib.Tactic.Linarith

/-!
# The mixed volume inequality for the local prescription problem

The density of (1.1) is unnormalized. We first identify the common
factor relating its integral against a support function to the mixed
quermassintegral, then apply (1.5). For even supports the translation
in the uniqueness theorem vanishes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

/-- Uniqueness for the prescribed area measure on even supports. -/
theorem eq_of_P_eq (hk : 0 < k) (hkn : k ≤ n)
    (hf : Regular f) (hp : Positive f) (hg : Regular g) (hq : Positive g)
    (he : P k f = P k g) : f = g := by
  obtain ⟨K, _, hK, rfl⟩ := body_of_positive hf hp
  obtain ⟨L, _, hL, rfl⟩ := body_of_positive hg hq
  have ha : areaMeasure (n - (n-k)) K = areaMeasure (n - (n-k)) L := by
    rw [Nat.sub_sub_self hkn,
      areaMeasure_of_prescribed hkn hf.c2_on (prescribed_of_positive hk hkn hf hp),
      areaMeasure_of_prescribed hkn hg.c2_on (prescribed_of_positive hk hkn hg hq), he]
  obtain ⟨x, hx⟩ := solution_translate (i := n-k) (by omega) hK hL ha
  have h (y : Ambient n) : K.innerSupportFun y = L.innerSupportFun y + ⟪x,y⟫ := by
    rw [hx, innerSupportFun_vadd]
    ring
  funext y
  have hneg := h (-y)
  rw [hf.even, hg.even, inner_neg_right] at hneg
  linarith [h y]

namespace Kernel

/-- The integral of $g$ against the density $p_k(f)$. -/
def moment (k : ℕ) (f g : Ambient n → ℝ) :=
  ∫ u : Directions n, g u.val * P k f u ∂area n

theorem moment_integrable (k : ℕ) (hf : Regular f) (hg : Regular g) :
    Integrable (fun u : Directions n => g u.val * P k f u) (area n) :=
  (hg.cont_value.mul (hf.cont_P k)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem moment_pos (hk : 0 < k) (hkn : k ≤ n)
    (hf : Regular f) (hp : Positive f) (hg : Regular g) (hq : Positive g) :
    0 < moment k f g := by
  have h (u : Directions n) : 0 < g u.val * P k f u := mul_pos (hq.value u) (P_pos hk hkn hf hp u)
  obtain ⟨u⟩ := directions_nonempty n
  exact integral_pos_of_integrable_nonneg_ne_zero (hg.cont_value.mul (hf.cont_P k))
    (moment_integrable k hf hg) (fun v => (h v).le) (h u).ne'

theorem mixed_eq (hkn : k ≤ n) {K : ConvexBody (Ambient n)}
    (hK : K.IsC2Plus) (hf : Regular K.innerSupportFun) (L : ConvexBody (Ambient n)) :
    mixedQuermassintegral (n-k) K L =
      (((n : ℝ) + 1)⁻¹ / (n.choose k : ℝ)) * moment k K.innerSupportFun L.innerSupportFun := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have he : moment k K.innerSupportFun L.innerSupportFun =
      (n.choose k : ℝ) * ∫ u : Directions n, L.innerSupportFun u.val * Area.density k K u ∂area n := by
    rw [moment, P_eq_density hkn hf (K := K) rfl, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  rw [he, ← mul_assoc, div_mul_cancel₀ _ hc.ne', mixed_quermass_integral _ _ (Nat.sub_le n k),
    Nat.sub_sub_self hkn, areaMeasure_def]
  exact congrArg (((n : ℝ) + 1)⁻¹ * ·)
    (integral_mixedAreaMeasure_eq_integral_of_isC2Plus
      (Nat.succ_pos n) (Area.smooth_tuple hK k) (fun u => L.innerSupportFun u.val))

theorem minkowski (hk : 0 < k) (hkn : k ≤ n)
    (hf : Regular f) (hp : Positive f) (hg : Regular g) (hq : Positive g) :
    moment k f f ^ k * moment k g g ≤ moment k f g ^ (k+1) := by
  obtain ⟨K, hK, _, rfl⟩ := body_of_positive hf hp
  obtain ⟨L, hL, _, rfl⟩ := body_of_positive hg hq
  have h := quermassintegralMixed_genMinkowski (i := k+1) (by omega) (by omega) K L
  rw [show n+1-(k+1) = n-k by omega, Nat.add_sub_cancel,
    ← mixedQuermassintegral_self, ← mixedQuermassintegral_self,
    mixed_eq hkn hK hf K, mixed_eq hkn hL hg L, mixed_eq hkn hK hf L, mul_pow, mul_pow] at h
  let c := ((n : ℝ) + 1)⁻¹ / (n.choose k : ℝ)
  have hc : 0 < c := div_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  apply le_of_mul_le_mul_left _ (pow_pos hc (k+1))
  refine le_trans (le_of_eq ?_) h
  dsimp only [c]
  rw [pow_succ]
  ring

end Kernel
end ChristoffelMinkowski.Zhang
