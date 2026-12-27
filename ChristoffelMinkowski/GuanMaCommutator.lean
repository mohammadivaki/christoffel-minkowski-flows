module

public import ChristoffelMinkowski.NewtonCodazzi
public import ChristoffelMinkowski.MixedRadii
import Mathlib.Tactic.Ring

/-!
# The spherical commutator in Guan and Ma, Proposition 3.2

In a principal frame at a point let W be the support Hessian. Along the
great circle in direction j we use the parallel frame. For i ≠ j the
i-th vector is constant in the ambient space. Differentiating twice gives
Wᵢᵢ;ⱼⱼ − Wⱼⱼ;ᵢᵢ = Wᵢᵢ − Wⱼⱼ. The fourth derivatives cancel by symmetry.
-/

@[expose] public section
noncomputable section

open Set Filter Topology Metric Real Matrix
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Homotopy NewtonInequality

variable {n : ℕ}

section Symmetry
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

private theorem third_swap (h : ContDiffAt ℝ 3 f x) (a b c : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b c =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a c b := by
  have he : (fun y => fderiv ℝ (fderiv ℝ f) y b c) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ f) y c b := by
    filter_upwards [h.eventually (by simp)] with y hy
    exact hy.isSymmSndFDerivAt (by norm_num) _ _
  have hd := ((h.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hi (v w : E) := ((hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply
    (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a

private theorem fourth_swap (h : ContDiffAt ℝ ∞ f x) (a b c d : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b c d =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a b d c := by
  have he : (fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b c d) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y b d c := by
    filter_upwards [(h.of_le (show 3 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
      (by simp)] with y hy
    exact third_swap hy _ _ _
  have hd := (((h.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)
  have hi (v w : E) := (((hd.hasFDerivAt.clm_apply (hasFDerivAt_const b x)).clm_apply
    (hasFDerivAt_const v x)).clm_apply (hasFDerivAt_const w x)).fderiv
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [hi, hi] at hh
  simpa using DFunLike.congr_fun hh a

private theorem fourth_pairs (h : ContDiffAt ℝ ∞ f x) (a b : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x a a b b =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x b b a a := by
  have hd := h.fderiv_right (m := 3) (by simp)
  have he := hd.fderiv_right (m := 2) (by norm_num)
  rw [third_swap hd a a b, he.isSymmSndFDerivAt (by simp) a b,
    fourth_swap h b a a b, third_swap hd b a b]

end Symmetry

def twice (g : ℝ → ℝ) : ℝ := deriv (deriv g) 0

private theorem circle_second {f : Ambient n → ℝ} {x a b : Ambient n}
    (h : ContDiffAt ℝ ∞ f x) (ha : ⟪a,a⟫ = 1) :
    twice (fun t => form f (cos t • x + sin t • b) a a) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) x b b a a -
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x x a a -
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x b b x +
      fderiv ℝ (fderiv ℝ f) x x x - fderiv ℝ (fderiv ℝ f) x b b := by
  let c (t : ℝ) := cos t • x + sin t • b
  let v (t : ℝ) := -sin t • x + cos t • b
  have hc : c 0 = x := by simp [c]
  have hv : v 0 = b := by simp [v]
  have dc (t) : HasDerivAt c (v t) t :=
    ((Real.hasDerivAt_cos t).smul_const x).add ((Real.hasDerivAt_sin t).smul_const b)
  have dv : HasDerivAt v (-x) 0 := by
    simpa [v] using! (((Real.hasDerivAt_sin 0).neg.smul_const x).add
      ((Real.hasDerivAt_cos 0).smul_const b))
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  have hf := he.fderiv_right (m := ∞) (by simp)
  let d (t : ℝ) := fderiv ℝ (fderiv ℝ (fderiv ℝ f)) (c t) (v t) a a -
      fderiv ℝ (fderiv ℝ f) (c t) (v t) (c t)
  have hder : deriv (fun t => form f (c t) a a) =ᶠ[𝓝 (0 : ℝ)] d := by
    have hc' : Tendsto c (𝓝 0) (𝓝 x) := hc ▸ (dc 0).continuousAt
    filter_upwards [hc'.eventually ((h.of_le (show 3 ≤ (∞ : WithTop ℕ∞) by simp)).eventually
      (by simp))] with t ht
    have h₁ := ht.fderiv_right (m := 2) (by norm_num)
    have h₂ := h₁.fderiv_right (m := 1) (by norm_num)
    have hA := (((h₂.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (dc t)).clm_apply
      (hasDerivAt_const _ a)).clm_apply (hasDerivAt_const _ a)
    have hB := ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dc t)).sub
      (((h₁.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dc t)).clm_apply (dc t))
    refine ((hA.add (hB.mul_const ⟪a,a⟫)).congr_deriv ?_).deriv
    rw [ha]; simp [Function.comp_apply, d]
    ring
  change deriv (deriv (fun t => form f (c t) a a)) 0 = _
  rw [hder.deriv_eq]
  rw [← hc] at hf he
  have hA := ((((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dc 0)).clm_apply
    dv).clm_apply (hasDerivAt_const _ a)).clm_apply (hasDerivAt_const _ a)
  have hB := (((he.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dc 0)).clm_apply
    dv).clm_apply (dc 0)
  refine ((hA.sub hB).congr_deriv ?_).deriv
  simp [Function.comp_apply, hc, hv]
  ring

namespace Parallel

variable (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (j i : Fin n) (t : ℝ)

def axis : Directions n :=
  ⟨direction B u j, by rw [mem_sphere, dist_zero_right]; exact (basis B u).norm_eq_one j⟩

def point : Directions n := circle u (axis B u j) (perpendicular B u j) t

def vector : Ambient n :=
  if i = j then -sin t • u.val + cos t • direction B u j else direction B u i

/-- Component Wᵢᵢ along the great circle in direction j. -/
def component : ℝ :=
  form B.s (point B u j t).val (vector B u j i t) (vector B u j i t)

@[simp] theorem point_zero : point B u j 0 = u := by
  apply Subtype.ext
  simp [point, circle]

@[simp] theorem vector_zero : vector B u j i 0 = direction B u i := by
  by_cases h : i = j <;> simp [vector, h]

theorem dot (a b : Fin n) :
    ⟪direction B u a, direction B u b⟫ = if a = b then 1 else 0 :=
  (basis B u).inner_eq_ite _ _

theorem normal : ⟪direction B u i, u.val⟫ = 0 := by
  rw [real_inner_comm, perpendicular]

theorem nx : ⟪u.val, u.val⟫ = 1 := by simp

theorem tangent : ⟪(point B u j t).val, vector B u j i t⟫ = 0 := by
  by_cases h : i = j
  · simp only [point, circle, axis, vector, h, ↓reduceIte, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, normal, perpendicular, dot, nx]
    ring
  · simp [point, circle, axis, vector, h, Ne.symm h, inner_add_left, real_inner_smul_left,
      perpendicular, dot]

def frame (B : WeakLimit.Support (Ambient n) n) (u : Directions n) (j : Fin n)
    (t : ℝ) (i : Fin n) : Tangent (point B u j t) :=
  ⟨vector B u j i t, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (tangent _ _ _ _ _)⟩

theorem orthonormal : Orthonormal ℝ (frame B u j t) := by
  refine orthonormal_iff_ite.mpr fun a b => ?_
  change ⟪vector B u j a t, vector B u j b t⟫ = _
  by_cases ha : a = j <;> by_cases hb : b = j
  · simp only [vector, ha, hb, ↓reduceIte, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, normal, perpendicular, dot, nx]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · simp [vector, ha, hb, Ne.symm hb, inner_add_left, real_inner_smul_left, perpendicular, dot]
  · simp [vector, ha, hb, inner_add_right, real_inner_smul_right, normal, dot]
  · simp [vector, ha, hb, dot]

theorem matrix :
    ∃ M ∈ doublyStochastic ℝ (Fin n),
      (fun i => component B u j i t) = M *ᵥ B.radii (point B u j t) := by
  let _ : Nonempty (Fin n) := ⟨j⟩
  let e := basis B (point B u j t)
  let f := OrthonormalBasis.mk (orthonormal B u j t)
    ((orthonormal B u j t).linearIndependent.span_eq_top_of_card_eq_finrank
      (Module.finrank_eq_card_basis e.toBasis).symm).ge
  refine ⟨_, transition_stochastic f e, funext fun a => ?_⟩
  have he := quadratic B (point B u j t) (frame B u j t a)
  change component _ _ _ _ _ = ∑ b, ⟪e b, f a⟫ ^ 2 * _
  simp only [f, OrthonormalBasis.coe_mk]
  exact he.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem trace :
    (∑ i, component B u j i t) = pk 1 (B.radii (point B u j t)) := by
  obtain ⟨M, hM, he⟩ := matrix B u j t
  rw [pk_one]
  change ∑ i, (fun i => component B u j i t) i = _
  rw [he, sum_mulVec_of_mem_doublyStochastic hM]

theorem component_zero : component B u j i 0 = B.radii u i := by
  rw [component, point_zero, vector_zero, direction, quadratic]
  simp [OrthonormalBasis.inner_eq_ite, mul_ite]

theorem smooth : ContDiffAt ℝ ∞ (component B u j i) 0 := by
  have hc : ContDiffAt ℝ ∞ (fun t => (point B u j t).val) 0 := by
    simp only [point, circle]
    fun_prop
  have hv : ContDiffAt ℝ ∞ (vector B u j i) 0 := by
    unfold vector
    by_cases h : i = j <;> simp only [h, ↓reduceIte] <;> fun_prop
  have h := B.smooth (point B u j 0)
  have hd := h.fderiv_right (m := ∞) (by simp)
  have he := hd.fderiv_right (m := ∞) (by simp)
  exact (((he.comp (f := fun t => (point B u j t).val) 0 hc).clm_apply hv).clm_apply hv).add
    (((h.comp (f := fun t => (point B u j t).val) 0 hc).sub ((hd.comp (f := fun t => (point B u j t).val) 0 hc).clm_apply hc)).mul (hv.inner ℝ hv))

private theorem third_rotate {f : Ambient n → ℝ} {x : Ambient n} (h : ContDiffAt ℝ ∞ f x)
    (a : Ambient n) : fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a a x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x x a a := by
  rw [third_swap (h.of_le (by simp)) a a x,
    (h.fderiv_right (m := ∞) (by simp)).isSymmSndFDerivAt (by simp) a x]

/-- Commuting the two second derivatives of the support Hessian. -/
theorem commutator :
    twice (component B u j i) - twice (component B u i j) = B.radii u i - B.radii u j := by
  by_cases h : i = j
  · simp [h]
  have hi : ⟪direction B u i, direction B u i⟫ = 1 := by rw [dot, ite_eq_left rfl]
  have hj : ⟪direction B u j, direction B u j⟫ = 1 := by rw [dot, ite_eq_left rfl]
  rw [← component_zero B u i i, ← component_zero B u j j]
  unfold component
  rw [point_zero, point_zero, vector_zero, vector_zero, form, form, hi, hj]
  simp only [vector, ite_eq_right h, ite_eq_right (Ne.symm h), point, circle, axis]
  rw [circle_second (B.smooth u) hi, circle_second (B.smooth u) hj,
    fourth_pairs (B.smooth u) (direction B u j) (direction B u i),
    third_rotate (B.smooth u) (direction B u i), third_rotate (B.smooth u) (direction B u j)]
  ring

end Parallel

end ChristoffelMinkowski.GuanMa
