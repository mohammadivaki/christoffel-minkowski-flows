module

public import ChristoffelMinkowski.Circle
public import ChristoffelMinkowski.Radii
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Support functions, principal radii and the strict data
-/

public section
noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ContDiff

namespace ChristoffelMinkowski.WeakLimit

open Homotopy

theorem second_nonneg {f d : ℝ → ℝ} {a : ℝ}
    (hm : ∀ t, f 0 ≤ f t)
    (hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (d t) t)
    (hdd : HasDerivAt d a 0) : 0 ≤ a := by
  have hmin : IsLocalMin f 0 := Eventually.of_forall hm
  have hd₀ := hmin.hasDerivAt_eq_zero hd.self_of_nhds
  by_contra! h
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), HasDerivAt f (d t) t ∧ d t < 0 := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hdd.tendsto_slope_zero_right.eventually_lt_const h] with t ht ht' hdt
    simp only [zero_add, hd₀, sub_zero, smul_eq_mul] at hdt
    exact ⟨ht, neg_of_mul_neg_right hdt (inv_nonneg.mpr (le_of_lt ht'))⟩
  obtain ⟨r, hr, hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hneg
  have hcont : ContinuousOn f (Icc 0 r) := by
    intro t ht
    rcases ht.1.eq_or_lt with he | hlt
    · subst t
      exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hI ⟨hlt, ht.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f d hr hcont
    (fun _ ht => (hI (Ioo_subset_Ioc_self ht)).1)
  have hcn := (hI (Ioo_subset_Ioc_self hc)).2
  rw [he] at hcn
  exact hcn.not_ge (div_nonneg (sub_nonneg.mpr (hm r)) (sub_nonneg.mpr (le_of_lt hr)))

abbrev Sphere (E : Type*) [NormedAddCommGroup E] := ↥(sphere (0 : E) 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n k : ℕ}

/-- A unit tangent vector as an element of the orthogonal complement of u. -/
@[expose] def tangent (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0) : (ℝ ∙ u.val)ᗮ :=
  ⟨v.val, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ho⟩

/-- An ambient function smooth near the sphere, with ordered principal radii.
The frame at u diagonalizes the support Hessian on all unit tangent vectors.
Positivity of the function fixes the origin inside the body. -/
structure Support (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) where
  s : E → ℝ
  smooth : ∀ u : Sphere E, ContDiffAt ℝ ∞ s u.val
  positive : ∀ u : Sphere E, 0 < s u.val
  radii : Sphere E → Fin n → ℝ
  ordered : ∀ u, Monotone (radii u)
  principal : ∀ u : Sphere E, ∃ e : OrthonormalBasis (Fin n) ℝ (ℝ ∙ u.val)ᗮ,
    ∀ (v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      HasRadius u v ho (fun x => s x.val) (∑ i, radii u i * ⟪e i, tangent u v ho⟫ ^ 2)

namespace Support

variable (S : Support E n)

/-- Rank of the support Hessian. -/
@[expose] def rank (u : Sphere E) : ℕ :=
  (Finset.univ.filter fun i => S.radii u i ≠ 0).card

@[expose] def Strict : Prop := ∀ u i, 0 < S.radii u i

@[expose] def Solves (k : ℕ) (φ : E → ℝ) : Prop :=
  ∀ u : Sphere E, pk k (S.radii u) = φ u.val

/-- Strict positivity in every unit tangent direction. -/
theorem strict_hessian (hs : S.Strict) (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0) :
    ∃ r > 0, HasRadius u v ho (fun x => S.s x.val) r := by
  obtain ⟨e, he⟩ := S.principal u
  refine ⟨_, ?_, he v ho⟩
  have ht : ‖tangent u v ho‖ = 1 := norm_eq_of_mem_sphere v
  have hsum : (∑ i, ⟪e i, tangent u v ho⟫ ^ 2) = 1 := by
    rw [e.sum_sq_inner_right, ht, one_pow]
  apply Finset.sum_pos' (fun i _ => mul_nonneg (hs u i).le (sq_nonneg _))
  by_contra! h
  have h0 : (∑ i, ⟪e i, tangent u v ho⟫ ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    exact le_antisymm (le_of_mul_le_mul_left (by simpa using h i hi) (hs u i)) (sq_nonneg _)
  exact zero_ne_one (h0.symm.trans hsum)

end Support

/-- Convergence of all derivatives on the sphere for ambient extensions. -/
@[expose] def SmoothLimit (ψ : ℕ → E → ℝ) (φ : E → ℝ) : Prop :=
  ∀ m : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ m (ψ j))
    (iteratedFDeriv ℝ m φ) atTop (sphere (0 : E) 1)

theorem SmoothLimit.pointwise {ψ : ℕ → E → ℝ} {φ : E → ℝ} (h : SmoothLimit ψ φ)
    (u : Sphere E) : Tendsto (fun j => ψ j u.val) atTop (𝓝 (φ u.val)) := by
  have H := (h 0).tendsto_at u.prop
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
  simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
    ((continuousMultilinearCurryFin0 ℝ E ℝ).continuous.tendsto _).comp H

section Data

variable [MeasurableSpace E] (μ : Measure (Sphere E))

/-- Data satisfying the strict support Hessian inequality in (1.3). -/
structure StrictData (k : ℕ) (φ : E → ℝ) : Prop where
  smooth : ∀ u : Sphere E, ContDiffAt ℝ ∞ φ u.val
  positive : ∀ u : Sphere E, 0 < φ u.val
  moment : (∫ u, φ u.val • u.val ∂μ) = 0
  strict : ∀ (u v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
    ∃ r > 0, HasRadius u v ho (fun x => φ x.val ^ (-(1 : ℝ) / k)) r

end Data

end ChristoffelMinkowski.WeakLimit
