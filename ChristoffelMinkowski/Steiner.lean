module

public import ChristoffelMinkowski.GaussEmbedding
public import ChristoffelMinkowski.SphereRotations
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalization of Guan and Ma, equation (3.1)

We remove the first spherical harmonics by translation. The Gram form of
linear functions on the sphere is positive definite, so this translation
is unique. Reflection in a hyperplane shows that the resulting support
function is positive in every direction. Thus the Steiner point lies in
the interior even without a common interior ball for the family.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology Submodule
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa

open Spherical Homotopy
variable {n : ℕ}

def Orthogonal (B : WeakLimit.Support (Ambient n) n) : Prop :=
  (∫ u : Directions n, B.s u.val • u.val ∂area n) = 0

private theorem int_linear (z : Ambient n) :
    Integrable (fun u : Directions n => ⟪z,u.val⟫ • u.val) (area n) :=
  (((continuous_const (y := z)).inner (𝕜 := ℝ) continuous_subtypeVal).smul
    (continuous_subtypeVal (p := fun v : Ambient n => v ∈ sphere (0 : Ambient n) 1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

def gram (n : ℕ) : Ambient n →ₗ[ℝ] Ambient n where
  toFun z := ∫ u : Directions n, ⟪z,u.val⟫ • u.val ∂area n
  map_add' x y := by
    simp_rw [inner_add_left, add_smul]
    exact integral_add (int_linear x) (int_linear y)
  map_smul' c x := by
    simp_rw [real_inner_smul_left, mul_smul]
    exact integral_smul _ _

private theorem gram_pos {z : Ambient n} (hz : z ≠ 0) : 0 < ⟪z,gram n z⟫ := by
  change 0 < ⟪z, ∫ u : Directions n, ⟪z,u.val⟫ • u.val ∂area n⟫
  rw [← integral_inner (𝕜 := ℝ) (int_linear z) z]
  simp_rw [real_inner_smul_right, ← sq]
  let w : Directions n := ⟨‖z‖⁻¹ • z, by simp [norm_smul, hz]⟩
  have hc : Continuous (fun u : Directions n => ⟪z,u.val⟫ ^ 2) :=
    (continuous_const.inner continuous_subtypeVal).pow 2
  refine hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := w)
    (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) ?_
  simp [w, real_inner_smul_right, hz]

theorem gram_bijective (n : ℕ) : Function.Bijective (gram n) := by
  have hi : Function.Injective (gram n) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    by_contra hn
    have h := gram_pos hn
    rw [hz, inner_zero_right] at h
    exact lt_irrefl _ h
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

/-- The translation that makes the support orthogonal to the linear functions. -/
def steiner (B : WeakLimit.Support (Ambient n) n) : Ambient n :=
  (LinearEquiv.ofBijective (gram n) (gram_bijective n)).symm
    (∫ u : Directions n, B.s u.val • u.val ∂area n)

variable (B : WeakLimit.Support (Ambient n) n)

def shifted (z : Ambient n) (x : Ambient n) := B.s x - ⟪z,x⟫

theorem steiner_iff (z : Ambient n) :
    (∫ u : Directions n, shifted B z u.val • u.val ∂area n) = 0 ↔ z = steiner B := by
  have hi : Integrable (fun u : Directions n => B.s u.val • u.val) (area n) :=
    ((Newton.Smooth.cont B.smooth).smul continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L := LinearEquiv.ofBijective (gram n) (gram_bijective n)
  simp only [shifted, sub_smul]
  rw [integral_sub hi (int_linear z), sub_eq_zero, eq_comm]
  exact L.eq_symm_apply.symm

private def reflectionAt (u : Directions n) : Ambient n ≃ₗᵢ[ℝ] Ambient n :=
  (ℝ ∙ u.val)ᗮ.reflection

private theorem reflection_formula (u v : Directions n) :
    (Newton.sphereIso (reflectionAt u) v).val = v.val - (2 * ⟪u.val,v.val⟫) • u.val := by
  change reflectionAt u v.val = _
  simp [reflectionAt, reflection_orthogonal_apply, reflection_singleton_apply, two_mul, add_smul, two_smul]

private theorem reflected_height (u v : Directions n) :
    ⟪u.val,(Newton.sphereIso (reflectionAt u) v).val⟫ = -⟪u.val,v.val⟫ := by
  rw [reflection_formula, inner_sub_right, real_inner_smul_right]
  simp
  ring

private theorem shifted_support (hs : B.Strict) (z : Ambient n) (v w : Directions n) :
    ⟪B.gauss v.val - z, w.val⟫ ≤ shifted B z w.val := by
  rw [inner_sub_left, shifted]
  exact sub_le_sub (B.gauss_mem (B.body_support hs) v w) le_rfl

/-- If the shifted support were nonpositive at u, reflection from the upper
hemisphere into the lower one would only increase the support. -/
private theorem reflected_le (hs : B.Strict) (z : Ambient n) (u : Directions n)
    (h : shifted B z u.val ≤ 0) (v : Directions n) (hv : 0 ≤ ⟪u.val,v.val⟫) :
    shifted B z v.val ≤ shifted B z (Newton.sphereIso (reflectionAt u) v).val := by
  apply le_trans _ (shifted_support B hs z v _)
  rw [reflection_formula, inner_sub_right, real_inner_smul_right]
  have he : ⟪B.gauss v.val - z, v.val⟫ = shifted B z v.val := by
    rw [inner_sub_left, B.gauss_normal, shifted]
  rw [he]
  exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg zero_le_two hv) ((shifted_support B hs z v u).trans h)))

theorem steiner_interior (hs : B.Strict) (u : Directions n) :
    0 < shifted B (steiner B) u.val := by
  let z := steiner B
  let R := Newton.sphereIso (reflectionAt u)
  let s := fun v : Directions n => shifted B z v.val
  let F := fun v : Directions n => s v * ⟪u.val,v.val⟫
  have hc : Continuous s :=
    (Newton.Smooth.cont B.smooth).sub (continuous_const.inner continuous_subtypeVal)
  have hcF : Continuous F := hc.mul (continuous_const.inner continuous_subtypeVal)
  have h₀ : (∫ v, F v ∂area n) = 0 := by
    have hi : Integrable (fun v : Directions n => s v • v.val) (area n) :=
      (hc.smul continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_inner (𝕜 := ℝ) hi u.val
    rw [show (∫ v : Directions n, s v • v.val ∂area n) = 0 from (steiner_iff B z).mpr rfl,
      inner_zero_right] at hh
    simpa [F, real_inner_smul_right] using hh
  have h₁ : (∫ v, F (R v) ∂area n) = 0 :=
    ((Newton.sphereIso_preserving (reflectionAt u)).integral_comp R.measurableEmbedding F).trans h₀
  by_contra! h
  have hneg : 0 ≤ fun v => -(F v + F (R v)) := by
    intro v
    change 0 ≤ -(s v * ⟪u.val,v.val⟫ + s (R v) * ⟪u.val,(R v).val⟫)
    rw [show ⟪u.val,(R v).val⟫ = -⟪u.val,v.val⟫ from reflected_height u v,
      mul_neg, ← sub_eq_add_neg, ← sub_mul, neg_nonneg]
    rcases le_total 0 ⟪u.val,v.val⟫ with hv | hv
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (reflected_le B hs z u h v hv)) hv
    · have hR : R (R v) = v := Subtype.ext (reflection_reflection _ _)
      have hr : 0 ≤ ⟪u.val,(R v).val⟫ :=
        (reflected_height u v).symm ▸ neg_nonneg.mpr hv
      have hh : s (R v) ≤ s (R (R v)) := reflected_le B hs z u h (R v) hr
      rw [hR] at hh
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh) hv
  have hstrict : -(F u + F (R u)) ≠ 0 := by
    have hR : R u = -u := by
      apply Subtype.ext
      rw [show (R u).val = _ from reflection_formula u u]
      simp [two_smul]
    have ha : s u + s (-u) > 0 := by
      simp only [s, shifted, coe_neg_sphere, inner_neg_right]
      have hB := B.positive (-u)
      rw [coe_neg_sphere] at hB
      linarith [B.positive u]
    have hsu : s u ≤ 0 := h
    rw [hR]
    simp only [F, coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one, mul_neg]
    linarith
  have hp := (hcF.add (hcF.comp R.continuous)).neg.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := area n) (x := u) (HasCompactSupport.of_compactSpace _) hneg hstrict
  simp only [Pi.neg_apply, Pi.add_apply] at hp
  rw [integral_neg, integral_add (hcF.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hcF.comp R.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)),
    h₀, show (∫ v, (F ∘ R) v ∂area n) = 0 from h₁] at hp
  simp at hp

/-- Translating to the Steiner point fixes all the principal radii and
preserves the full curvature equation. -/
def normalize (hs : B.Strict) : WeakLimit.Support (Ambient n) n where
  s := shifted B (steiner B)
  smooth u := (B.smooth u).sub (contDiffAt_const.inner ℝ contDiffAt_id)
  positive := steiner_interior B hs
  radii := B.radii
  ordered := B.ordered
  principal u := by
    obtain ⟨e,he⟩ := B.principal u
    refine ⟨e, fun v ho => ?_⟩
    simpa only [interpolate_one, sub_self, zero_add, one_mul] using!
      radius_interpolate u v ho (τ := 1) (steiner B) (he v ho)

theorem normalized (hs : B.Strict) : Orthogonal (normalize B hs) :=
  (steiner_iff B _).mpr rfl

end ChristoffelMinkowski.GuanMa
