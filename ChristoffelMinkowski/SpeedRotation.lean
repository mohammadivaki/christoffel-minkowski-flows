module

public import ChristoffelMinkowski.PinchingTest
public import ChristoffelMinkowski.SpeedConcavity
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Rotation of two principal axes

The restriction of the speed to the symmetric matrices is invariant under
orthogonal changes of basis. A rotation in one plane determines the second
derivative in the corresponding off-diagonal direction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching
open Evolution

variable {n k : ℕ}

def edge (p q : Fin n) : Entries n :=
  fun i j => if p ≠ q ∧ (i = p ∧ j = q ∨ i = q ∧ j = p) then 1 else 0

variable {p q : Fin n} {c s : ℝ}

private def plane (p q : Fin n) (c s : ℝ) : Entries n := fun i j =>
  if i = p then (if j = p then c else if j = q then -s else 0)
  else if i = q then (if j = p then s else if j = q then c else 0)
  else if i = j then 1 else 0

private def axis (p q : Fin n) : Fin n → ℝ := Pi.single p 1 - Pi.single q 1

private def tilt (p q : Fin n) (c s : ℝ) (x : Fin n → ℝ) :=
  diagonalMatrix x + ((x q - x p) * (s*c)) • edge p q +
    ((x q - x p) * (s*s)) • diagonalMatrix (axis p q)

private theorem plane_sum (hpq : p ≠ q) (c s : ℝ) (x : Fin n → ℝ) (a b : Fin n) :
    (∑ j, x j * plane p q c s j a * plane p q c s j b) =
    x p * plane p q c s p a * plane p q c s p b +
    x q * plane p q c s q a * plane p q c s q b +
    (if a ≠ p ∧ a ≠ q ∧ a = b then x a else 0) := by
  let f := fun j => x j * plane p q c s j a * plane p q c s j b
  let z := if a ≠ p ∧ a ≠ q ∧ a = b then x a else 0
  have he (j) : f j = (if j = p then f p else 0) + (if j = q then f q else 0) +
      (if j = a then z else 0) := by
    by_cases hj : j = p
    · subst j
      by_cases ha : a = p
      · subst a
        simp [z, hpq]
      simp [hpq, Ne.symm ha]
    by_cases hj' : j = q
    · subst j
      by_cases ha : a = q
      · subst a
        simp [z, Ne.symm hpq]
      simp [Ne.symm hpq, Ne.symm ha]
    by_cases ha : j = a
    · subst j
      simp [f, z, plane, hj, hj']
    simp [f, plane, hj, hj', ha]
  change (∑ j, f j) = f p + f q + z
  rw [sum_congr rfl fun j _ => he j]
  simp [sum_add_distrib]

private theorem tilt_apply (hpq : p ≠ q) (hcs : c ^ 2 + s ^ 2 = 1) (x : Fin n → ℝ)
    (a b : Fin n) :
    tilt p q c s x a b = ∑ j, x j * plane p q c s j a * plane p q c s j b := by
  rw [plane_sum hpq]
  have hc : c*c = 1 - s*s := by linarith
  by_cases ha : a = p
  · subst a
    by_cases hb : b = p
    · subst b
      simp [tilt, axis, plane, edge, diagonalMatrix, hpq, Ne.symm hpq]
      linarith only [congrArg (fun r => x p * r) hc]
    by_cases hb' : b = q
    · subst b
      simp [tilt, axis, plane, edge, diagonalMatrix, hpq, Ne.symm hpq]
      ring
    simp [tilt, plane, edge, diagonalMatrix, hpq, Ne.symm hpq, hb, hb', Ne.symm hb]
  by_cases ha' : a = q
  · subst a
    by_cases hb : b = p
    · subst b
      simp [tilt, axis, plane, edge, diagonalMatrix, hpq, Ne.symm hpq]
      ring
    by_cases hb' : b = q
    · subst b
      simp [tilt, axis, plane, edge, diagonalMatrix, hpq, Ne.symm hpq]
      linarith only [congrArg (fun r => x q * r) hc]
    simp [tilt, plane, edge, diagonalMatrix, hpq, Ne.symm hpq, hb, hb', Ne.symm hb']
  simp [tilt, plane, edge, diagonalMatrix, axis, hpq, Ne.symm hpq, ha, ha']

private theorem spectral_tilt (hpq : p ≠ q) (hcs : c ^ 2 + s ^ 2 = 1) (P : Frame n) :
    Spectral P (tilt p q c s P.κ) := by
  refine ⟨plane p q c s, ?_, ?_, tilt_apply hpq hcs _⟩
  · intro a b
    simpa [tilt, diagonalMatrix] using (tilt_apply hpq hcs (fun _ => 1) a b).symm
  · intro j
    by_cases hj : j = p
    · subst j
      have he (a) : plane p q c s p a * plane p q c s p a =
          (if a = p then c^2 else 0) + (if a = q then s^2 else 0) := by
        by_cases ha : a = p
        · subst a
          simp [plane, hpq, sq]
        by_cases ha' : a = q <;> simp [plane, ha, ha', Ne.symm hpq, sq]
      simp only [he, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
      exact hcs
    by_cases hj' : j = q
    · subst j
      have he (a) : plane p q c s q a * plane p q c s q a =
          (if a = p then s^2 else 0) + (if a = q then c^2 else 0) := by
        by_cases ha : a = p
        · subst a
          simp [plane, hpq, Ne.symm hpq, sq]
        by_cases ha' : a = q <;> simp [plane, ha, ha', Ne.symm hpq, sq]
      simp only [he, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true]
      exact (add_comm _ _).trans hcs
    simp [plane, hj, hj']

variable {P : Frame n} {F : Entries n → ℝ}

private theorem speed_along (S : SpeedDerivatives P F) (hD : S.D ≠ 0)
    {W U : ℝ → Entries n} {V : Entries n} (hw : W 0 = h P)
    (hu : ∀ t, HasDerivAt W (U t) t) (hv : HasDerivAt U V 0) :
    ∃ d : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => F (W r)) (d t) t) ∧
      HasDerivAt d (S.D₂ (U 0) (U 0) + S.D V) 0 := by
  have hn : fderiv ℝ F (h P) ≠ 0 := by rw [S.first.fderiv]; exact hD
  have ht : Tendsto W (𝓝 0) (𝓝 (h P)) := by rw [← hw]; exact (hu 0).continuousAt
  refine ⟨fun t => fderiv ℝ F (W t) (U t), ?_, ?_⟩
  · filter_upwards [ht.eventually (S.second.continuousAt.eventually_ne hn)] with t hne
    have hd : DifferentiableAt ℝ F (W t) := by
      by_contra hf
      exact hne (fderiv_zero_of_not_differentiableAt hf)
    exact hd.hasFDerivAt.comp_hasDerivAt _ (hu t)
  · have hs : HasFDerivAt (fderiv ℝ F) S.D₂ (W 0) := hw.symm ▸ S.second
    simpa only [Function.comp_apply, hw, S.first.fderiv, add_comm] using!
      (hs.comp_hasDerivAt 0 (hu 0)).clm_apply hv

private theorem rotating_path (P : Frame n) (p q : Fin n) :
    ∃ U : ℝ → Entries n,
      (∀ t, HasDerivAt (fun r => tilt p q (Real.cos r) (Real.sin r) P.κ) (U t) t) ∧
      U 0 = (P.κ q - P.κ p) • edge p q ∧
      HasDerivAt U ((2 * (P.κ q - P.κ p)) • diagonalMatrix (axis p q)) 0 := by
  let d := P.κ q - P.κ p
  let a := fun t => Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)
  let b := fun t => Real.cos t * Real.sin t + Real.sin t * Real.cos t
  let U := fun t => (d * a t) • edge p q + (d * b t) • diagonalMatrix (axis p q)
  refine ⟨U, fun t => ?_, by simp [U, a, b, d], ?_⟩
  · have H := ((((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).const_mul d).smul_const
      (edge p q)).const_add (diagonalMatrix P.κ)
    exact H.add ((((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t)).const_mul d).smul_const
      (diagonalMatrix (axis p q)))
  · have hc := Real.hasDerivAt_cos 0
    have hs := Real.hasDerivAt_sin 0
    have ha : HasDerivAt a 0 0 := by
      simpa [a] using! (hc.mul hc).add (hs.mul hs.neg)
    have hb : HasDerivAt b 2 0 := by
      simpa [b, one_add_one_eq_two] using! (hc.mul hs).add (hs.mul hc)
    simpa only [U, d, mul_zero, zero_smul, zero_add, mul_comm _ (2 : ℝ)] using!
      ((ha.const_mul d).smul_const (edge p q)).add
        ((hb.const_mul d).smul_const (diagonalMatrix (axis p q)))

/-- For distinct curvatures, the speed is constant along the rotation
orbit of the diagonal Weingarten matrix. -/
theorem edge_distinct (S : SpeedDerivatives P F)
    (hF : ∀ (Q : Frame n) (M : Entries n), Spectral Q M → F M = curvatureSpeed k Q.κ)
    (_hp : ∀ i, 0 < P.κ i) (hD : S.D ≠ 0) {p q : Fin n} (hpq : p ≠ q)
    (hne : P.κ p ≠ P.κ q) :
    (-(S.D₂ (edge p q) (edge p q)) / 2) * (P.κ q - P.κ p) = P.dF p - P.dF q := by
  let W := fun r => tilt p q (Real.cos r) (Real.sin r) P.κ
  have hw : W 0 = h P := by simpa [W, tilt] using (show diagonalMatrix P.κ = h P from rfl)
  have he (r : ℝ) : F (W r) = curvatureSpeed k P.κ :=
    hF P _ (spectral_tilt hpq (Real.cos_sq_add_sin_sq r) P)
  obtain ⟨U, hu, hu₀, hv⟩ := rotating_path P p q
  obtain ⟨d, hd, hd'⟩ := speed_along S hD hw hu hv
  have hd₀ : d =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hd] with r hr
    rw [funext he] at hr
    exact hr.unique (hasDerivAt_const _ _)
  have hz := (hd'.congr_of_eventuallyEq hd₀.symm).unique (hasDerivAt_const _ _)
  have hdiag : S.D (diagonalMatrix (axis p q)) = P.dF p - P.dF q := by
    simp [S.diagonal, diagonalMatrix, axis, Pi.single_apply, mul_sub, mul_ite, sum_sub_distrib]
  simp only [hu₀, map_smul, smul_apply, smul_eq_mul, hdiag] at hz
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne.symm)
  linarith only [hz]

private theorem spectral_axis (hpq : p ≠ q) (he : P.κ p = P.κ q) (t : ℝ) :
    Spectral { P with κ := P.κ + t • axis p q } (h P + t • edge p q) := by
  let c := Real.sqrt (1/2)
  have hc : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  let x := P.κ + t • axis p q
  have hd : x q - x p = -2 * t := by
    simp [x, axis, hpq, Ne.symm hpq, he]
    ring
  have h₁ : (x q - x p) * (-c * c) = t := by
    rw [hd, neg_mul c c, ← sq, hc]
    ring
  have h₂ : (x q - x p) * (-c * -c) = -t := by
    rw [hd, neg_mul_neg, ← sq, hc]
    ring
  have hm : diagonalMatrix x = h P + t • diagonalMatrix (axis p q) := by
    funext a b
    by_cases hab : a = b <;> simp [diagonalMatrix, h, hab, x]
  have hr : tilt p q c (-c) x = h P + t • edge p q := by
    rw [tilt, h₁, h₂, hm, neg_smul, add_right_comm, add_neg_cancel_right]
  rw [← hr]
  exact spectral_tilt hpq (by rw [neg_sq, hc]; norm_num) _

private theorem hessian_line {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) (k : ℕ) (v : Fin n → ℝ) :
    ∃ D : ℝ → ℝ, (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r : ℝ => curvatureSpeed k (x + r • v))
      (D t) t) ∧ HasDerivAt D (diagonalHessian k x v) 0 := by
  let D := fun t : ℝ => fderiv ℝ (curvatureSpeed k) (x + t • v) v
  refine ⟨D, ?_, ?_⟩
  · have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (x + t • v) i := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun t : ℝ => x i + t * v i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (hc.tendsto 0).eventually_const_lt (by simpa using hx i)
    filter_upwards [hn] with t ht
    have hc : HasDerivAt (fun r : ℝ => x + r • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    exact (differentiableAt_curvatureSpeed k ht).hasFDerivAt.comp_hasDerivAt _ hc
  · have hdiff : DifferentiableAt ℝ (fderiv ℝ (curvatureSpeed k)) x :=
      ((contDiffAt_curvatureSpeed k hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hh : HasDerivAt (fun t : ℝ => fderiv ℝ (curvatureSpeed k) (x + t • v))
        (fderiv ℝ (fderiv ℝ (curvatureSpeed k)) x v) 0 :=
      hdiff.hasFDerivAt.hasLineDerivAt v
    simpa only [D, diagonalHessian, map_zero, add_zero] using hh.clm_apply (hasDerivAt_const _ v)

theorem speed_hessian_line (S : SpeedDerivatives P F) (hp : ∀ i, 0 < P.κ i)
    (hD : S.D ≠ 0) {M : Entries n} {v : Fin n → ℝ}
    (heq : ∀ t : ℝ, F (h P + t • M) = curvatureSpeed k (P.κ + t • v)) :
    S.D₂ M M = diagonalHessian k P.κ v := by
  let W := fun r : ℝ => h P + r • M
  have hw : W 0 = h P := by simp [W]
  have hu (t : ℝ) : HasDerivAt W M t := by
    simpa [W] using ((hasDerivAt_id' t).smul_const M).const_add (h P)
  obtain ⟨d, hd, hd'⟩ := speed_along (W := W) (U := fun _ => M) (V := 0)
    S hD hw hu (hasDerivAt_const _ _)
  simp only [map_zero, add_zero] at hd'
  obtain ⟨D, hD₁, hD₂⟩ := hessian_line hp k v
  have hh : d =ᶠ[𝓝 0] D := by
    filter_upwards [hd, hD₁] with t ht ht'
    exact ht.unique (ht'.congr_of_eventuallyEq (Eventually.of_forall heq))
  exact hd'.unique (hD₂.congr_of_eventuallyEq hh)

/-- At a repeated eigenvalue a fixed rotation by π/4 carries the
off-diagonal variation to a diagonal variation with opposite entries. -/
theorem edge_equal (S : SpeedDerivatives P F)
    (hF : ∀ (Q : Frame n) (M : Entries n), Spectral Q M → F M = curvatureSpeed k Q.κ)
    (hp : ∀ i, 0 < P.κ i) (hD : S.D ≠ 0) {p q : Fin n} (hpq : p ≠ q)
    (he : P.κ p = P.κ q) :
    S.D₂ (edge p q) (edge p q) = diagonalHessian k P.κ (Pi.single p 1 - Pi.single q 1) := by
  apply speed_hessian_line S hp hD
  intro t
  exact hF { P with κ := P.κ + t • axis p q } _ (spectral_axis hpq he t)

end ChristoffelMinkowski.Pinching
