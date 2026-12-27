module

public import ChristoffelMinkowski.Embedding
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A smooth local left inverse on the sphere

We modify the extension off the sphere so that its differential sends
the radial unit vector to the given unit normal. The inverse function
theorem then applies in the ambient space.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChristoffelMinkowski.Spherical

theorem smooth_left_inverse {n : ℕ} {Z : Ambient n → Ambient n} (u : Directions n)
    (hZ : ContDiffAt ℝ ∞ Z u.val)
    (hinj : Set.InjOn (fderiv ℝ Z u.val) (Tangent u : Set (Ambient n)))
    (v : Directions n) (htan : ∀ w ∈ Tangent u, ⟪v.val, fderiv ℝ Z u.val w⟫ = 0) :
    ∃ f : Ambient n → Ambient n, ContDiffAt ℝ ∞ f (Z u.val) ∧
      ∀ᶠ w : Directions n in 𝓝 u, f (Z w.val) = w.val := by
  let D := fderiv ℝ Z u.val
  let b := v.val - D u.val
  let q := fun w : Ambient n => (1 / 2 : ℝ) • (‖w‖ ^ 2 - 1)
  let F := fun w : Ambient n => Z w + q w • b
  have he (w : Directions n) : F w.val = Z w.val := by simp [F, q]
  have hq : ContDiffAt ℝ ∞ q u.val :=
    (contDiffAt_const (c := (1 / 2 : ℝ))).smul
      ((contDiff_norm_sq ℝ).contDiffAt.sub (contDiffAt_const (c := (1 : ℝ))))
  have hs : ContDiffAt ℝ ∞ F u.val := hZ.add (hq.smul contDiffAt_const)
  have hdq : HasFDerivAt q (innerSL ℝ u.val) u.val := by
    refine ((((hasStrictFDerivAt_norm_sq u.val).hasFDerivAt.sub_const 1).const_smul
      (1 / 2 : ℝ))).congr_fderiv ?_
    ext w
    simp [two_smul]
    ring
  let L := D + (innerSL ℝ u.val).smulRight b
  have hd : HasFDerivAt F L u.val :=
    (hZ.differentiableAt (by simp)).hasFDerivAt.add (hdq.smul_const b)
  have hL (w : Ambient n) :
      L w = D (w - ⟪u.val,w⟫ • u.val) + ⟪u.val,w⟫ • v.val := by
    change D w + ⟪u.val,w⟫ • (v.val - D u.val) = _
    rw [smul_sub, map_sub, map_smul]
    abel
  have hker (w : Ambient n) (hw : L w = 0) : w = 0 := by
    let x := w - ⟪u.val,w⟫ • u.val
    have hx : x ∈ Tangent u := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      simp [x, inner_sub_right, real_inner_smul_right]
    rw [hL] at hw
    have hv := congrArg (fun z => ⟪v.val,z⟫) hw
    change ⟪v.val, D x + ⟪u.val,w⟫ • v.val⟫ = ⟪v.val, (0 : Ambient n)⟫ at hv
    have hzero : ⟪u.val,w⟫ = 0 := by
      simpa [inner_add_right, D, htan x hx, real_inner_smul_right,
        real_inner_self_eq_norm_sq] using hv
    have hw' : w ∈ Tangent u :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hzero
    apply hinj hw' (Submodule.zero_mem _)
    rw [map_zero]
    simpa [hzero] using hw
  have hi : Function.Injective L := fun w z h =>
    sub_eq_zero.mp (hker (w - z) (by rw [map_sub, h, sub_self]))
  have hb : Function.Bijective L.toLinearMap :=
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  let e := (LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv
  have hde : HasFDerivAt F (e : Ambient n →L[ℝ] Ambient n) u.val := hd
  have hinv := hs.to_localInverse hde (by simp)
  have hleft := (hs.hasStrictFDerivAt hde (by simp)).eventually_left_inverse
  rw [he u] at hinv
  refine ⟨_, hinv, ?_⟩
  filter_upwards [continuous_subtypeVal.continuousAt.eventually hleft] with w hw
  rw [← he w]
  exact hw

end ChristoffelMinkowski.Spherical
