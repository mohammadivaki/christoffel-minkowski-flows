module

public import ChristoffelMinkowski.PaperSphere
import ChristoffelMinkowski.Supplement.Round
import ChristoffelMinkowski.PrincipalFrame
import ChristoffelMinkowski.RoundEllipticity

/-!
# An example outside the Guan–Ma hypothesis

For n = 2 and k = 1, the support function 1 + ⟪a,u⟫⁴ / 4 has positive
principal radii. Its first area density φ is even and smooth. At the
equator orthogonal to a, the support Hessian of 1 / φ takes the value
−1 in direction a.

This calculation verifies the nonnecessity assertion in Section 1
independently of the neighborhood theorem cited in [Zha94, Thm. 6.8].
It concerns one explicit family of smooth solutions.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Nonnecessity

open Spherical Homotopy

variable (a : Directions 2)

def support (u : Directions 2) : ℝ := 1 + ⟪a.val,u.val⟫ ^ 4 / 4

def datum (u : Directions 2) : ℝ :=
  2 + 3 * ⟪a.val,u.val⟫ ^ 2 - 9 * ⟪a.val,u.val⟫ ^ 4 / 2

theorem smooth_support : Paper.Smooth (support a) := by
  intro u
  refine ⟨fun x => 1 + ⟪a.val,x⟫ ^ 4 / 4, ?_, Eventually.of_forall fun _ => rfl⟩
  exact contDiffAt_const.add (((contDiffAt_const.inner ℝ contDiffAt_id).pow 4).div_const 4)

theorem smooth_datum : Paper.Smooth (datum a) := by
  intro u
  refine ⟨fun x => 2 + 3 * ⟪a.val,x⟫ ^ 2 - 9 * ⟪a.val,x⟫ ^ 4 / 2, ?_,
    Eventually.of_forall fun _ => rfl⟩
  have h : ContDiffAt ℝ ∞ (fun x => ⟪a.val,x⟫) u.val :=
    contDiffAt_const.inner ℝ contDiffAt_id
  exact (contDiffAt_const.add (contDiffAt_const.mul (h.pow 2))).sub
    ((contDiffAt_const.mul (h.pow 4)).div_const 2)

theorem even_support : Function.Even (support a) := by
  intro u
  simp only [support, coe_neg_sphere, inner_neg_right]
  ring

theorem even_datum : Function.Even (datum a) := by
  intro u
  simp only [datum, coe_neg_sphere, inner_neg_right]
  ring

theorem moment : (∫ u : Directions 2, datum a u • u.val ∂area 2) = 0 := by
  apply Round.moment_zero_of_even _ (even_datum a)
  unfold datum
  fun_prop

theorem support_pos (u : Directions 2) : 0 < support a u := by
  unfold support
  positivity

/-- The support Hessian on an arbitrary unit tangent vector. -/
theorem has_radius (u v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (support a)
      (1 - 3 * ⟪a.val,u.val⟫ ^ 4 / 4 + 3 * ⟪a.val,u.val⟫ ^ 2 * ⟪a.val,v.val⟫ ^ 2) := by
  let x (t : ℝ) := Real.cos t * ⟪a.val,u.val⟫ + Real.sin t * ⟪a.val,v.val⟫
  let d (t : ℝ) := -Real.sin t * ⟪a.val,u.val⟫ + Real.cos t * ⟪a.val,v.val⟫
  have hx (t : ℝ) : HasDerivAt x (d t) t :=
    ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)
  have hd : HasDerivAt d (-⟪a.val,u.val⟫) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.mul_const ⟪a.val,u.val⟫).add
      ((Real.hasDerivAt_cos 0).mul_const ⟪a.val,v.val⟫))
  refine ⟨fun t => x t ^ 3 * d t, Eventually.of_forall fun t => ?_, ?_⟩
  · simp only [support, circle, inner_add_right, real_inner_smul_right]
    refine ((((hx t).fun_pow 4).div_const 4).const_add 1).congr_deriv ?_
    norm_num
    ring
  · refine (((hx 0).fun_pow 3).mul hd).congr_deriv ?_
    norm_num [x,d,support]
    ring

theorem support_radius (u v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0) :
    Paper.radius (support a) u v ho =
       1 - 3 * ⟪a.val,u.val⟫ ^ 4 / 4 + 3 * ⟪a.val,u.val⟫ ^ 2 * ⟪a.val,v.val⟫ ^ 2 :=
  Paper.radius_eq (has_radius a u v ho)

theorem radius_lower (u v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0) :
    1 / 4 ≤ Paper.radius (support a) u v ho := by
  have h : |⟪a.val,u.val⟫| ≤ 1 := by simpa using abs_real_inner_le_norm a.val u.val
  have h₄ : ⟪a.val,u.val⟫ ^ 4 ≤ 1 := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs] using
      pow_le_one₀ (n := 4) (abs_nonneg _) h
  rw [support_radius]
  linarith [show 0 ≤ 3 * ⟪a.val,u.val⟫ ^ 2 * ⟪a.val,v.val⟫ ^ 2 by positivity]

/-- The trace of the support Hessian equals the prescribed polynomial.
The sum of the squared tangential components of the axis is
1 − ⟪a,u⟫², also at the two poles. -/
theorem prescribed : Prescribed 1 (support a) (datum a) := by
  intro u
  let f := Paper.radial (support a)
  have hf : Newton.Smooth f := Paper.smooth_iff.mp (smooth_support a)
  obtain ⟨r,e,he⟩ := diagonalize_radius hf u
  have ht (i : Fin 2) : ⟪u.val,(e i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
  have ha : Newton.Frame u.val (fun i => (e i).val) :=
    TangentFrame.toNewton ⟨by simp, ht, e.inner_eq_ite⟩
  let w (i : Fin 2) : Directions 2 :=
    ⟨(e i).val, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
  have hr (v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0) :
      HasRadius u v ho (support a) (∑ i, r i * ⟪e i,tangentVector u v ho⟫ ^ 2) := by
    have hn : ‖tangentVector u v ho‖ = 1 := norm_eq_of_mem_sphere v
    rw [← he (tangentVector u v ho) hn]
    simpa only [f, Paper.radial_val] using! WeakLimit.hasRadius_ambient u v ho (hf u)
  have hw (i : Fin 2) : r i = Paper.radius (support a) u (w i) (ht i) := by
    rw [Paper.radius_eq (hr (w i) (ht i)), show tangentVector u (w i) (ht i) = e i from rfl]
    simp only [e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨r,⟨fun i => ?_,e,hr⟩,?_⟩
  · rw [hw]
    exact lt_of_lt_of_le (by norm_num) (radius_lower a u (w i) (ht i))
  · have hs : ∑ i, ⟪a.val,(w i).val⟫ ^ 2 = 1 - ⟪a.val,u.val⟫ ^ 2 :=
      Continuation.Radial.projection_norm ha (norm_eq_of_mem_sphere a)
    rw [pk_one]
    simp_rw [hw, support_radius]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, hs, datum]
    norm_num
    ring

theorem datum_pos (u : Directions 2) : 0 < datum a u := by
  obtain ⟨r,h,he⟩ := prescribed a u
  rw [← he]
  exact pk_pos (by decide) h.1

/-- The solution in the inverse Gauss parametrization has a smooth boundary
and positive principal radii. -/
theorem solution :
    ∃ B : WeakLimit.Support (Ambient 2) 2,
      B.s = Paper.radial (support a) ∧ SmoothSolution 1 (Paper.radial (datum a)) B := by
  choose r hr he using prescribed a
  let B : WeakLimit.Support (Ambient 2) 2 := {
    s := Paper.radial (support a)
    smooth := Paper.smooth_iff.mp (smooth_support a)
    positive := fun u => by rw [Paper.radial_val]; exact support_pos a u
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by
      simp only [Paper.radial_val]
      exact ((hr u).reorder (Tuple.sort _)).2 }
  refine ⟨B,rfl,smooth_solution (fun u i => (hr u).1 _) ?_⟩
  intro u
  rw [Paper.radial_val]
  exact (pk_perm 1 (r u) (Tuple.sort _)).trans (he u)

/-- The body with support s is symmetric about the origin. -/
theorem symmetric (x : Ambient 2) :
    -x ∈ Approximation.body (support a) ↔ x ∈ Approximation.body (support a) := by
  have h (z : Ambient 2) (hz : z ∈ Approximation.body (support a)) :
      -z ∈ Approximation.body (support a) := by
    intro u
    simpa only [coe_neg_sphere, inner_neg_right, inner_neg_left, even_support a u]
      using hz (-u)
  exact ⟨fun hx => by simpa only [neg_neg] using h (-x) hx, h x⟩

/-- Along a meridian through an equatorial normal, φ has value 2 and
second derivative 6 at the equator. Consequently the radius of 1 / φ
in the meridional direction is 1 / 2 − 6 / 4 = −1. -/
theorem root_radius (u : Directions 2) (ho : ⟪u.val,a.val⟫ = 0) :
    Paper.radius (Paper.root 1 (datum a)) u a ho = -1 := by
  let g (t : ℝ) := datum a (circle u a ho t)
  let d (t : ℝ) := (6 * Real.sin t - 18 * Real.sin t ^ 3) * Real.cos t
  have ha : ⟪a.val,u.val⟫ = 0 := by rw [real_inner_comm,ho]
  have hg (t : ℝ) :
      g t = 2 + 3 * Real.sin t ^ 2 - 9 * Real.sin t ^ 4 / 2 := by
    simp [g,datum,circle,inner_add_right,real_inner_smul_right,ha]
  have h₀ : g 0 = 2 := by norm_num [hg]
  have hp (t : ℝ) : g t ≠ 0 := (datum_pos a _).ne'
  have hg' (t : ℝ) : HasDerivAt g (d t) t := by
    have h := Real.hasDerivAt_sin t
    rw [funext hg]
    refine ((((h.fun_pow 2).const_mul 3).const_add 2).sub
      (((h.fun_pow 4).const_mul 9).div_const 2)).congr_deriv ?_
    norm_num [d]
    ring
  have hd : HasDerivAt d 6 0 := by
    have h := Real.hasDerivAt_sin 0
    refine (((h.const_mul 6).sub ((h.fun_pow 3).const_mul 18)).mul
      (Real.hasDerivAt_cos 0)).congr_deriv ?_
    norm_num
  have hr (v : Directions 2) : Paper.root 1 (datum a) v = (datum a v)⁻¹ := by
    rw [Paper.root, Nat.cast_one, div_one, Real.rpow_neg_one]
  apply Paper.radius_eq
  refine ⟨fun t => -d t / g t ^ 2, Eventually.of_forall fun t => ?_, ?_⟩
  · simp only [hr]
    exact (hg' t).inv (hp t)
  · refine (hd.neg.div ((hg' 0).fun_pow 2) (pow_ne_zero _ (hp 0))).congr_deriv ?_
    rw [hr]
    norm_num [h₀,d,datum,ha]

theorem fails_weak_condition :
    ¬ ∀ (u v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0),
      0 ≤ Paper.radius (Paper.root 1 (datum a)) u v ho := by
  intro h
  have : Fact (Module.finrank ℝ (Ambient 2) = 2 + 1) := ⟨by simp [Ambient]⟩
  let e : OrthonormalBasis (Fin 2) ℝ (Tangent a) :=
    OrthonormalBasis.fromOrthogonalSpanSingleton 2 (norm_ne_zero_iff.mp (by simp))
  let u : Directions 2 := ⟨(e 0).val, by
    rw [mem_sphere, dist_zero_right]
    exact e.norm_eq_one 0⟩
  have ho : ⟪u.val,a.val⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e 0).prop
  have hh := h u a ho
  rw [root_radius a u ho] at hh
  norm_num at hh

/-- A smooth, positive, antipodally symmetric datum satisfies (1.2) and
admits a smooth strictly convex solution of (1.1), although the weak
Hessian inequality of Guan and Ma fails. -/
theorem guan_ma_not_necessary :
    ∃ (φ s : Directions 2 → ℝ) (B : WeakLimit.Support (Ambient 2) 2),
      Paper.Smooth φ ∧ (∀ u, 0 < φ u) ∧ Function.Even φ ∧
      (∫ u : Directions 2, φ u • u.val ∂area 2) = 0 ∧
      Paper.Smooth s ∧ (∀ u, 0 < s u) ∧ Function.Even s ∧
      (∀ x, -x ∈ Approximation.body s ↔ x ∈ Approximation.body s) ∧
      B.s = Paper.radial s ∧ SmoothSolution 1 (Paper.radial φ) B ∧ Prescribed 1 s φ ∧
      (∀ (u v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0), 1 / 4 ≤ Paper.radius s u v ho) ∧
      ¬ ∀ (u v : Directions 2) (ho : ⟪u.val,v.val⟫ = 0),
        0 ≤ Paper.radius (Paper.root 1 φ) u v ho := by
  obtain ⟨a⟩ := directions_nonempty 2
  obtain ⟨B,hB,h⟩ := solution a
  exact ⟨datum a, support a, B, smooth_datum a, datum_pos a, even_datum a, moment a,
    smooth_support a, support_pos a, even_support a, symmetric a, hB, h, prescribed a,
    radius_lower a, fails_weak_condition a⟩

end ChristoffelMinkowski.Nonnecessity
