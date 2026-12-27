module

public import ChristoffelMinkowski.GuanMaEntries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The minimum principle for the least principal radius

For the application of Guan and Ma's theorem in Section 7 it suffices to
propagate positive definiteness from one point. The Minkowski identities
yield such a point. At a first contact with a translated exponential
barrier, there is a smooth upper test for the least radius along each
great circle, namely the support Hessian on a parallel vector. The
first derivative test excludes contact at a zero of the least radius.
Thus the second derivative test is needed only at positive definite forms.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Homotopy Parallel

variable {n k : ℕ} {S : WeakLimit.Support (Ambient n) n}

/-- If σⱼ is positive at some point and j < n then σⱼ₊₁ is positive
at some point, by the Minkowski identity. -/
theorem rank_step (hm : Minkowski n) (hs : ∀ u i, 0 ≤ S.radii u i) {j : ℕ} (hj : j < n)
    (h : ∃ u, 0 < σ S j u) : ∃ u, 0 < σ S (j+1) u := by
  obtain ⟨x,hx⟩ := h
  have hc : Continuous (fun u : Directions n => S.s u.val * σ S j u) :=
    (continuous_iff_continuousAt.mpr fun u =>
      (S.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt).mul
      ((continuous_pk j).comp S.continuous_radii)
  have hi := integral_pos_of_integrable_nonneg_ne_zero hc (integrable_cont (area n) hc)
    (fun u => mul_nonneg (S.positive u).le (nonneg hs j u)) (mul_pos (S.positive x) hx).ne'
  have H := mul_pos (sub_pos.mpr (Nat.cast_lt (α := ℝ) |>.mpr hj)) hi
  rw [hm S hs j hj] at H
  by_contra! h
  have he : σ S (j+1) = 0 := funext fun u => le_antisymm (h u) (nonneg hs _ _)
  simp only [he,Pi.zero_apply,integral_zero,mul_zero] at H
  exact lt_irrefl _ H

theorem positive_point (hm : Minkowski n) (hs : ∀ u i, 0 ≤ S.radii u i) :
    ∃ u, ∀ i, 0 < S.radii u i := by
  have hp (j : ℕ) (hj : j ≤ n) : ∃ u, 0 < σ S j u := by
    induction j with
    | zero =>
      obtain ⟨x⟩ := directions_nonempty n
      exact ⟨x,(pos_iff hs _ _).mpr (Nat.zero_le _)⟩
    | succ j ih => exact rank_step hm hs hj (ih (Nat.le_of_succ_le hj))
  obtain ⟨x,hx⟩ := hp n le_rfl
  have hh := (pos_iff hs _ x).mp hx
  have hr : S.rank x = (Finset.univ : Finset (Fin n)).card :=
    le_antisymm (Finset.card_filter_le _ _) (by simpa using hh)
  exact ⟨x, fun i => (hs x i).lt_of_ne
    (Finset.card_filter_eq_iff.mp hr i (Finset.mem_univ _)).symm⟩

namespace Barrier

variable {u c : Directions n} {α β δ : ℝ} {j : Fin n}

def test (S : WeakLimit.Support (Ambient n) n) (u c : Directions n) (α β δ : ℝ)
    (j i : Fin n) (r : ℝ) :=
  barrier c α β δ (point S u i r) + (S.radii u j - barrier c α β δ u)

theorem test_zero (i) : test S u c α β δ j i 0 = S.radii u j := by
  rw [test,point_zero,add_sub_cancel]

theorem test_smooth (i) : ContDiffAt ℝ ∞ (test S u c α β δ j i) 0 := by
  unfold test barrier height point circle
  simp only [inner_add_right,real_inner_smul_right]
  fun_prop

theorem test_derivatives (i : Fin n) :
    deriv (test S u c α β δ j i) 0 = δ * Real.exp (α * height c u) * α * height c (axis S u i) ∧
    twice (test S u c α β δ j i) =
      δ * Real.exp (α * height c u) * α * (α * height c (axis S u i)^2 - height c u) := by
  let v := axis S u i
  let h (t) := height c (point S u i t)
  let p (t) := -Real.sin t * height c u + Real.cos t * height c v
  have h₀ : h 0 = height c u := by simp [h]
  have p₀ : p 0 = height c v := by simp [p]
  have hh (t) : HasDerivAt h (p t) t := by
    simpa only [h, p, height, point, circle, axis, v, inner_add_right, real_inner_smul_right] using!
      (((Real.hasDerivAt_cos t).mul_const (height c u)).add
        ((Real.hasDerivAt_sin t).mul_const (height c v)))
  have hp : HasDerivAt p (-height c u) 0 := by
    simpa [p] using! (((Real.hasDerivAt_sin 0).neg.mul_const (height c u)).add
      ((Real.hasDerivAt_cos 0).mul_const (height c v)))
  let b (t) := δ * (Real.exp (α * h t) * (α * p t))
  have hb (t) : HasDerivAt (test S u c α β δ j i) (b t) t :=
    (((((hh t).const_mul α).exp.sub_const (Real.exp (α * β))).const_mul δ).add_const _)
  have hb' : HasDerivAt b (δ * Real.exp (α * height c u) * α *
      (α * height c v ^ 2 - height c u)) 0 := by
    refine ((((hh 0).const_mul α).exp.mul (hp.const_mul α)).const_mul δ).congr_deriv ?_
    rw [h₀,p₀]
    ring
  rw [twice, show deriv (test S u c α β δ j i) = b from funext fun t => (hb t).deriv]
  refine ⟨?_,hb'.deriv⟩
  unfold b
  rw [h₀,p₀]
  change _ = _ * height c v
  ring

theorem lower_component {x : ℝ} (i : Fin n) (t : ℝ)
    (h : ∀ p, x ≤ S.radii (point S u i t) p) : x ≤ component S u i j t := by
  let w := point S u i t
  let z := frame S u i t j
  have he : ‖z‖ = 1 := (Parallel.orthonormal S u i t).norm_eq_one _
  change _ ≤ form S.s w.val z.val z.val
  rw [quadratic]
  calc
    _ = x * ∑ p, ⟪basis S w p,z⟫ ^ 2 := by
      rw [(basis S w).sum_sq_inner_right,he,one_pow,mul_one]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p) (sq_nonneg _)


/-- The diagonal entry of the support Hessian and any lower test
have the same first derivative at a point of contact. -/
theorem first_at_contact {i : Fin n} {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (h₀ : f 0 = S.radii u j) (hm : ∀ t p, f t ≤ S.radii (point S u i t) p) :
    covariant S u i j j = deriv f 0 := by
  have h : IsLocalMin (fun r => component S u i j r - f r) 0 := by
    refine Eventually.of_forall fun r => ?_
    change component _ _ _ _ 0 - f 0 ≤ component _ _ _ _ r - f r
    rw [component_zero,h₀,sub_self]
    exact sub_nonneg.mpr (lower_component _ _ (hm r))
  exact sub_eq_zero.mp (h.hasDerivAt_eq_zero
    ((entry_deriv S u i j j).sub (hf.differentiableAt (by simp)).hasDerivAt))

/-- The first derivative of a nonnegative principal component vanishes
at a zero. The gradient of the barrier does not vanish in the annulus. -/
theorem contact_pos (hs : ∀ v p, 0 ≤ S.radii v p)
    (hh : height c u ∈ Ico (0 : ℝ) 1) (hα : 0 < α) (hδ : 0 < δ)
    (hm : ∀ i t p, test S u c α β δ j i t ≤ S.radii (point S u i t) p) :
    0 < S.radii u j := by
  by_contra! h
  have hz : S.radii u j = 0 := le_antisymm h (hs _ _)
  have he (i : Fin n) : height c (axis S u i) = 0 := by
    have hmin : IsLocalMin (component S u i j) 0 := by
      refine Eventually.of_forall fun r => ?_
      change component _ _ _ _ 0 ≤ component _ _ _ _ r
      rw [component_zero,hz]
      exact lower_component _ _ (hs _)
    have hzero := hmin.hasDerivAt_eq_zero (entry_deriv S u i j j)
    rw [first_at_contact (test_smooth i) (test_zero i) (hm i),
      (test_derivatives i).1] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by positivity)
  have hsum := sum_height_sq c u (basis S u) (axis S u) (fun _ => rfl)
  simp only [he,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at hsum
  nlinarith [hh.1,hh.2]

end Barrier

/-- Only lower tests at positive definite forms enter the differential
inequality. No differentiability of any ordered eigenvalue is assumed. -/
def LeastRadiusTest (S : WeakLimit.Support (Ambient n) n) (k : ℕ) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
  ∀ (u : Directions n) (j : Fin n), (∀ p, 0 < S.radii u p) →
    ∀ f : Fin n → ℝ → ℝ, (∀ i, ContDiffAt ℝ ∞ (f i) 0) →
      (∀ i, f i 0 = S.radii u j) → (∀ i t p, f i t ≤ S.radii (point S u i t) p) →
      (∑ i, fderiv ℝ (pk k) (S.radii u) (Pi.single i 1) * twice (f i)) ≤
        C * Real.sqrt (∑ i, (deriv (f i) 0)^2) + D * S.radii u j

open Barrier in
theorem strict_of_test (hk : 0 < k) (hkn : k ≤ n) (hs : ∀ v i, 0 ≤ S.radii v i)
    (had : Admissible k S) (hmink : Minkowski n) (htest : LeastRadiusTest S k) :
    S.Strict := by
  let j : Fin n := ⟨0,hk.trans_le hkn⟩
  let w := fun u => S.radii u j
  have hw : Continuous w := (continuous_apply j).comp S.continuous_radii
  have h₀ (u) : 0 ≤ w u := hs u j
  have hmin (u) (p : Fin n) : w u ≤ S.radii u p := S.ordered u (Nat.zero_le p.val)
  obtain ⟨y,hy⟩ := positive_point hmink hs
  obtain ⟨a,b,ha,hell⟩ := ellipticity hk hs had
  intro x i
  by_contra! hx
  have hx' : w x = 0 := le_antisymm ((hmin x i).trans hx) (h₀ x)
  obtain ⟨c,z,hz,hβ,hβ',hp⟩ := tangent_cap (hk.trans_le hkn) hw h₀ ⟨x,hx'⟩ ⟨y,hy j⟩
  obtain ⟨γ,hγ,hγ'⟩ := exists_between hβ'
  obtain ⟨C,D,hC,hD,hineq⟩ := htest
  have hden : 0 < a * (1 - γ^2) := mul_pos ha (sub_pos.mpr (by nlinarith [hβ.trans hγ]))
  obtain ⟨α,hα'⟩ := exists_gt (max 1 ((C + D + (n : ℝ) * b) / (a * (1 - γ^2))))
  obtain ⟨hα₁,hα₂⟩ := max_lt_iff.mp hα'
  have hα := zero_lt_one.trans hα₁
  have hlarge := (div_lt_iff₀ hden).mp hα₂
  obtain ⟨δ,u,hδ,hlu,hhu,hle,hm⟩ := contact hw h₀ hz rfl hγ hγ' hp hα
  let B := δ * Real.exp (α * height c u) * α
  have hB : 0 < B := by unfold B; positivity
  have hwB : w u ≤ B := calc
    _ ≤ barrier c α (height c z) δ u := hle
    _ ≤ δ * Real.exp (α * height c u) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hδ.le
    _ ≤ B := le_mul_of_one_le_right (by positivity) hα₁.le
  let f := test S u c α (height c z) δ j
  have hm' (i t p) : f i t ≤ S.radii (point S u i t) p := by
    refine le_trans ?_ (hmin _ _)
    unfold f test
    rw [add_comm]
    exact le_sub_iff_add_le.mp (hm _)
  have hw' : 0 < w u := contact_pos hs ⟨hβ.le.trans hlu,hhu.trans hγ'⟩ hα hδ hm'
  have hq := hineq u j (fun p => hw'.trans_le (hmin u p)) f test_smooth test_zero hm'
  exact incompatible ha (hell u) hC hD hα hB hlarge (hβ.le.trans hlu) hhu.le hγ'
    (sum_height_sq c u (basis S u) (axis S u) (fun _ => rfl)) hwB
    (fun p => (test_derivatives p).1) (fun p => (test_derivatives p).2.ge) hq

end ChristoffelMinkowski.GuanMa
