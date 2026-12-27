module

public import ChristoffelMinkowski.AndrewsGradient
public import ChristoffelMinkowski.SpeedRotation
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Second derivatives of the speed at a principal frame

Conjugation by a coordinate reflection leaves the speed unchanged. Differentiating
twice removes the cross terms between distinct off-diagonal entries and between
diagonal and off-diagonal matrices. The argument also applies at a multiple
eigenvalue.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Pinching
open Evolution
namespace Spectral

variable {n k : ℕ} {P : Frame n} {F : Entries n → ℝ} {M L : Entries n}

theorem of_symmetric (P : Frame n) (hM : ∀ i j, M i j = M j i) :
    ∃ Q : Frame n, Spectral Q M := by
  let A := Matrix.of M
  have ha : A.IsHermitian := by
    change star A = A
    ext i j
    rw [Matrix.star_apply, star_trivial]
    exact hM _ _
  let U := ha.eigenvectorUnitary
  refine ⟨{P with κ := ha.eigenvalues}, fun j i => U.val i j, ?_, ?_, ?_⟩
  · intro a b
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using
      congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B a b) U.property.2
  · intro j
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using
      congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B j j) U.property.1
  · intro a b
    have H := ha.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at H
    change A a b = ∑ j, ha.eigenvalues j * U.val a j * U.val b j
    conv_lhs => rw [H]
    rw [Matrix.mul_apply]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, Function.comp_apply,
      RCLike.ofReal_real_eq_id, id_eq, mul_comm (ha.eigenvectorUnitary.val a j)]

theorem symmetric (hM : Spectral P M) (i j : Fin n) : M i j = M j i := by
  obtain ⟨R, _, _, h⟩ := hM
  rw [h, h j i]
  exact sum_congr rfl fun _ _ => by ring

def sign (a i : Fin n) : ℝ := if a = i then -1 else 1

def reflect (a : Fin n) (M : Entries n) : Entries n :=
  fun i j => sign a i * sign a j * M i j

theorem reflect_symmetric (hM : ∀ i j, M i j = M j i) (a i j : Fin n) :
    reflect a M i j = reflect a M j i := by
  rw [reflect, reflect, hM, mul_comm (sign a i)]

theorem reflected (hM : Spectral P M) (a : Fin n) : Spectral P (reflect a M) := by
  have hsq (i) : sign a i * sign a i = 1 := by unfold sign; split <;> norm_num
  obtain ⟨R, hR, hR', h⟩ := hM
  refine ⟨fun j i => sign a i * R j i, ?_, ?_, ?_⟩
  · intro i j
    rw [show (∑ l, sign a i * R l i * (sign a j * R l j)) =
        sign a i * sign a j * ∑ l, R l i * R l j from by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    rw [hR]
    by_cases h : i = j <;> simp [h, hsq]
  · intro j
    refine Eq.trans (sum_congr rfl ?_) (hR' j)
    intro i _
    rw [mul_mul_mul_comm, hsq, one_mul]
  · intro i j
    rw [reflect, h, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem compare_hessians {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ} {g : G → ℝ} {x : E} {y : G}
    {B : E →L[ℝ] E →L[ℝ] ℝ} {C : G →L[ℝ] G →L[ℝ] ℝ}
    (hB : HasFDerivAt (fderiv ℝ f) B x) (hC : HasFDerivAt (fderiv ℝ g) C y)
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (hg : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z)
    (v w : E) (p q : G)
    (he : ∀ t u : ℝ, f (x + t • v + u • w) = g (y + t • p + u • q)) :
    B v w = C p q := by
  have h₁ : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) w) (B v w) 0 := by
    have hh : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v)) (B v) 0 :=
      hB.hasLineDerivAt v
    simpa using hh.clm_apply (hasDerivAt_const (0 : ℝ) w)
  have h₂ : HasDerivAt (fun t : ℝ => fderiv ℝ g (y + t • p) q) (C p q) 0 := by
    have hh : HasDerivAt (fun t : ℝ => fderiv ℝ g (y + t • p)) (C p) 0 :=
      hC.hasLineDerivAt p
    simpa using hh.clm_apply (hasDerivAt_const (0 : ℝ) q)
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  have ha : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have hh : ContinuousAt (fun t : ℝ => x + t • v) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hh.tendsto
  have hb : Tendsto (fun t : ℝ => y + t • p) (𝓝 0) (𝓝 y) := by
    have hh : ContinuousAt (fun t : ℝ => y + t • p) 0 := by fun_prop
    simpa only [zero_smul, add_zero] using hh.tendsto
  filter_upwards [ha.eventually hf, hb.eventually hg] with t ht ht'
  have hu : HasDerivAt (fun u : ℝ => f (x + t • v + u • w)) (fderiv ℝ f (x + t • v) w) 0 :=
    ht.hasFDerivAt.hasLineDerivAt w
  simp_rw [he] at hu
  exact hu.unique (ht'.hasFDerivAt.hasLineDerivAt q)

variable (S : SpeedDerivatives P F)
    (hF : ∀ (Q : Frame n) (M : Entries n), Spectral Q M → F M = curvatureSpeed k Q.κ)
    (hp : ∀ i, 0 < P.κ i) (hD : S.D ≠ 0)

include hD in
private theorem diff_near : ∀ᶠ z in 𝓝 (h P), DifferentiableAt ℝ F z := by
  filter_upwards [S.second.continuousAt.eventually_ne (show fderiv ℝ F (h P) ≠ 0 from
    S.first.fderiv.symm ▸ hD)] with z hz
  exact by_contra fun hn => hz (fderiv_zero_of_not_differentiableAt hn)

include hD hF hp in
private theorem diagonal_hessian (v : Fin n → ℝ) :
    S.D₂ (diagonalMatrix v) (diagonalMatrix v) = diagonalHessian k P.κ v := by
  have hc := (contDiffAt_curvatureSpeed k hp).fderiv_right (m := ∞) (by simp)
  have he : ∀ᶠ z in 𝓝 P.κ, DifferentiableAt ℝ (curvatureSpeed k) z := by
    have hh : ∀ᶠ z in 𝓝 P.κ, ∀ i, 0 < z i := eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hp i))
    exact hh.mono fun _ hz => differentiableAt_curvatureSpeed k hz
  refine compare_hessians S.second (hc.differentiableAt (by simp)).hasFDerivAt
    (diff_near S hD) he _ _ v v ?_
  intro t u
  have hh : h P + t • diagonalMatrix v + u • diagonalMatrix v =
      diagonalMatrix (P.κ + t • v + u • v) := by
    funext a b
    by_cases hab : a = b <;> simp [h, diagonalMatrix, hab]
  rw [hh]
  exact hF {P with κ := P.κ + t • v + u • v} _ (spectral_diagonal _)

include hD hF in
private theorem reflected_hessian (hM : ∀ i j, M i j = M j i)
    (hL : ∀ i j, L i j = L j i) (a : Fin n) :
    S.D₂ M L = S.D₂ (reflect a M) (reflect a L) := by
  refine compare_hessians S.second S.second (diff_near S hD) (diff_near S hD) _ _ _ _ ?_
  intro t u
  have hh : reflect a (h P + t • M + u • L) = h P + t • reflect a M + u • reflect a L := by
    funext i j
    simp only [reflect, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      simp [sign]; split <;> ring
    rw [ite_eq_right hij]
    ring
  obtain ⟨Q, hQ⟩ := of_symmetric P (M := h P + t • M + u • L) (by
    intro i j
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [hM i j, hL i j, (show h P i j = h P j i from (spectral_diagonal P).symmetric i j)])
  rw [← hh, hF Q _ hQ, hF Q _ (hQ.reflected a)]

theorem edge_symm (p q : Fin n) : edge p q = edge q p := by
  funext i j
  simp only [edge, ne_comm (a := p) (b := q), or_comm (a := i = p ∧ j = q)]

theorem edge_zero (p : Fin n) : edge p p = 0 := by
  funext i j
  simp [edge]

private theorem edge_symmetric (p q i j : Fin n) : edge p q i j = edge p q j i := by
  simp only [edge]
  split <;> split <;> grind

private theorem edge_sign (p q : Fin n) : reflect p (edge p q) = -edge p q := by
  funext i j
  simp only [reflect, edge, Pi.neg_apply]
  split
  · rename_i h
    rcases h with ⟨hpq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [sign, hpq]
  simp

private theorem projection (hM : ∀ i j, M i j = M j i) (p q : Fin n) (hpq : p ≠ q) :
    M - reflect p M - (reflect q M - reflect p (reflect q M)) =
      (4 * M p q) • edge p q := by
  funext i j
  simp only [reflect, edge, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sign]
  by_cases hip : p = i
  · subst i
    by_cases hjq : q = j
    · subst j; simp [hpq, Ne.symm hpq]; ring
    simp [hpq, Ne.symm hpq, hjq, Ne.symm hjq]
  by_cases hjp : p = j
  · subst j
    by_cases hiq : q = i
    · subst i; simp [hpq, Ne.symm hpq, hM q p]; ring
    simp [hpq, Ne.symm hpq, hiq, Ne.symm hiq, hip, Ne.symm hip]
  simp [hip, Ne.symm hip, hjp, Ne.symm hjp]

include hD hF in
private theorem hessian_edge (hM : ∀ i j, M i j = M j i) (p q : Fin n) :
    S.D₂ M (edge p q) = M p q * S.D₂ (edge p q) (edge p q) := by
  by_cases he : p = q
  · subst p; simp [edge_zero]
  have h₁ := reflected_hessian S hF hD hM (edge_symmetric p q) p
  have h₂ := reflected_hessian S hF hD hM (edge_symmetric p q) q
  have h₃ := reflected_hessian S hF hD (reflect_symmetric hM q) (edge_symmetric p q) p
  have hq : reflect q (edge p q) = -edge p q := by rw [edge_symm p q, edge_sign]
  rw [edge_sign, map_neg] at h₁ h₃
  rw [hq, map_neg] at h₂
  have hh := congrArg (S.D₂.flip (edge p q)) (projection hM p q he)
  simp only [map_sub, map_smul, ContinuousLinearMap.flip_apply, smul_eq_mul] at hh
  linarith only [h₁, h₂, h₃, hh]

private theorem diagonal_symmetric (v : Fin n → ℝ) (i j : Fin n) :
    diagonalMatrix v i j = diagonalMatrix v j i := by
  by_cases h : i = j
  · rw [h]
  simp [diagonalMatrix, h, Ne.symm h]

include hF hD in
private theorem edge_diagonal (p q : Fin n) (v : Fin n → ℝ) :
    S.D₂ (edge p q) (diagonalMatrix v) = 0 := by
  have hh := reflected_hessian S hF hD (edge_symmetric p q) (diagonal_symmetric v) p
  have hd : reflect p (diagonalMatrix v) = diagonalMatrix v := by
    funext i j
    by_cases h : i = j
    · subst j; simp [reflect, sign, diagonalMatrix]; split <;> ring
    simp [reflect, diagonalMatrix, h]
  rw [edge_sign, hd] at hh
  change S.D₂.flip (diagonalMatrix v) (edge p q) =
    S.D₂.flip (diagonalMatrix v) (-edge p q) at hh
  rw [map_neg, ContinuousLinearMap.flip_apply] at hh
  linarith

private theorem decompose (hM : ∀ i j, M i j = M j i) :
    M = diagonalMatrix (fun i => M i i) +
      (1/2 : ℝ) • ∑ p, ∑ q, M p q • edge p q := by
  funext i j
  simp only [Pi.add_apply, diagonalMatrix, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    have hh (p q : Fin n) : edge p q i i = 0 := by simp only [edge]; split <;> grind
    simp [hh]
  have hh (p q : Fin n) : edge p q i j =
      (if p = i then if q = j then 1 else 0 else 0) +
      (if p = j then if q = i then 1 else 0 else 0) := by
    unfold edge
    split_ifs <;> grind
  simp [hh, h, mul_add, mul_ite, sum_add_distrib, hM j i]
  ring

private theorem decompose_linear (hM : ∀ i j, M i j = M j i) (L : Entries n →L[ℝ] ℝ) :
    L M = L (diagonalMatrix (fun i => M i i)) +
      (1/2 : ℝ) * ∑ p, ∑ q, M p q * L (edge p q) := by
  have hh := congrArg L (decompose hM)
  simpa only [map_add, map_smul, smul_eq_mul, map_sum] using hh

def dividedDifference (p q : Fin n) : ℝ := -(S.D₂ (edge p q) (edge p q)) / 2

theorem dividedDifference_symm (p q : Fin n) :
    dividedDifference S p q = dividedDifference S q p := by
  rw [dividedDifference, dividedDifference, edge_symm p q]

theorem dividedDifference_zero (p : Fin n) : dividedDifference S p p = 0 := by
  simp [dividedDifference, edge_zero]

include hF hD hp in
theorem hessian_expansion (hM : ∀ i j, M i j = M j i) :
    S.D₂ M M = diagonalHessian k P.κ (fun i => M i i) -
      ∑ p, ∑ q, dividedDifference S p q * M p q ^ 2 := by
  let v := fun i => M i i
  have hd : S.D₂ M (diagonalMatrix v) = diagonalHessian k P.κ v := by
    have hh := decompose_linear hM (S.D₂.flip (diagonalMatrix v))
    simp only [ContinuousLinearMap.flip_apply, edge_diagonal S hF hD, mul_zero,
      sum_const_zero, add_zero] at hh
    exact hh.trans (diagonal_hessian S hF hp hD v)
  rw [decompose_linear hM (S.D₂ M)]
  change S.D₂ M (diagonalMatrix v) + _ = _
  rw [hd, sub_eq_add_neg]
  congr 1
  simp only [mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    rw [hessian_edge S hF hD hM, dividedDifference]
    ring

end Spectral
end ChristoffelMinkowski.Pinching
