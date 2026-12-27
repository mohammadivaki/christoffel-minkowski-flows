module

public import ChristoffelMinkowski.Embedding
public import ChristoffelMinkowski.Gauss
public import ChristoffelMinkowski.NewtonCodazzi
public import ChristoffelMinkowski.SupportCriterion
public import Mathlib.Analysis.Convex.Strict

/-!
# The hypersurface of a strictly convex support function

The restriction of X = s u + ∇s to the sphere is the inverse Gauss map.
Its differential on the tangent space is the support Hessian, whose
eigenvalues are the principal radii. For strict data the differential
maps the tangent space onto itself. Thus every tangent vector is the
velocity of a curve in the image. Uniqueness of the supporting normal
then implies injectivity.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.WeakLimit.Support

open Spherical Homotopy

variable {n k : ℕ} (B : Support (Ambient n) n)

theorem gauss_smooth (u : Directions n) : ContDiffAt ℝ ∞ B.gauss u.val := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := (B.smooth u).fderiv_right (m := ∞) (by simp)
  exact ((B.smooth u).smul contDiffAt_id).add
    ((L.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_id).smul contDiffAt_id))

/-- The inverse Gauss parametrization as a continuous map on the unit sphere. -/
def embedding : C(Directions n, Ambient n) :=
  ⟨fun u => B.gauss u.val, continuous_iff_continuousAt.mpr fun u =>
    (B.gauss_smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt⟩

private theorem gauss_inner (x w : Ambient n) :
    ⟪B.gauss x, w⟫ = (B.s x - fderiv ℝ B.s x x) * ⟪x,w⟫ + fderiv ℝ B.s x w := by
  simp only [gauss, sphericalGradient, inner_add_left, inner_sub_left,
    real_inner_smul_left, toDual_symm_apply]
  ring

/-- Pair the differential of X in direction v with a fixed ambient vector w. -/
theorem gauss_derivative (u : Directions n) (v w : Ambient n) :
    ⟪fderiv ℝ B.gauss u.val v, w⟫ = Newton.form B.s u.val w v -
      fderiv ℝ (fderiv ℝ B.s) u.val v u.val * ⟪u.val, w⟫ := by
  let x := fun t : ℝ => u.val + t • v
  have hx : HasDerivAt x v 0 := by
    simpa [x] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u.val
  have hw := hasDerivAt_const (0 : ℝ) w
  have hL := Newton.along ((B.smooth u).fderiv_right (m := ∞) (by simp)) v
  have hg := (Newton.along (B.gauss_smooth u) v).inner ℝ hw
  have hd := (((Newton.along (B.smooth u) v).sub (hL.clm_apply hx)).mul
    (hx.inner ℝ hw)).add (hL.clm_apply hw)
  simp_rw [B.gauss_inner] at hg
  have he := hg.unique hd
  simp only [x, zero_smul, add_zero, inner_zero_right, zero_add, map_zero, mul_zero, Pi.sub_apply] at he
  rw [he, Newton.form, real_inner_comm w v]
  ring

theorem derivative_tangent (u : Directions n) (v : Tangent u) :
    fderiv ℝ B.gauss u.val v.val ∈ Tangent u := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  rw [real_inner_comm, B.gauss_derivative, Newton.form, h,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_zero, add_zero,
    mul_one, sub_self]

/-- The differential restricted to the tangent space in the normal parametrization. -/
def dGauss (u : Directions n) : Tangent u →ₗ[ℝ] Tangent u :=
  LinearMap.codRestrict _ ((fderiv ℝ B.gauss u.val).toLinearMap.comp (Tangent u).subtype)
    (B.derivative_tangent u)

theorem dGauss_component (u : Directions n) (v : Tangent u) (i : Fin n) :
    ⟪Newton.basis B u i, B.dGauss u v⟫ = B.radii u i * ⟪Newton.basis B u i, v⟫ := by
  rw [real_inner_comm]
  change ⟪fderiv ℝ B.gauss u.val v.val, (Newton.basis B u i).val⟫ = _
  rw [B.gauss_derivative, Newton.bilinear, Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    (Newton.basis B u i).prop, mul_zero, sub_zero]
  simp [OrthonormalBasis.inner_eq_ite, mul_ite, ite_mul]

theorem dGauss_eigen (u : Directions n) (i : Fin n) :
    B.dGauss u (Newton.basis B u i) = B.radii u i • Newton.basis B u i := by
  rw [← (Newton.basis B u).sum_repr' (B.dGauss u (Newton.basis B u i))]
  simp [B.dGauss_component, OrthonormalBasis.inner_eq_ite, mul_ite, ite_smul]

theorem dGauss_bijective (hs : B.Strict) (u : Directions n) :
    Function.Bijective (B.dGauss u) := by
  have hi : Function.Injective (B.dGauss u) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hz (i : Fin n) : ⟪Newton.basis B u i, v⟫ = 0 := by
      apply (mul_eq_zero.mp _).resolve_left (hs u i).ne'
      rw [← B.dGauss_component, hv, inner_zero_right]
    rw [← (Newton.basis B u).sum_repr' v]
    simp [hz]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

private lemma tangent_curve (u : Directions n) (v : Tangent u) :
    ∃ c : ℝ → Directions n, c 0 = u ∧ HasDerivAt (fun r => (c r).val) v.val 0 := by
  by_cases h : v.val = 0
  · rw [h]
    exact ⟨fun _ => u, rfl, hasDerivAt_const _ _⟩
  let w : Directions n := ⟨‖v.val‖⁻¹ • v.val, by simp [norm_smul, h]⟩
  have ho : ⟪u.val, w.val⟫ = 0 := by
    simp [w, real_inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.prop]
  let f := fun r : ℝ => r * ‖v.val‖
  refine ⟨fun r => circle u w ho (f r), Subtype.ext (by simp [circle, f]), ?_⟩
  have hd : HasDerivAt (fun r => (circle u w ho r).val) w.val (f 0) := by
    simpa [f, circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const w.val))
  have hf : HasDerivAt f ‖v.val‖ 0 := by
    simpa [f] using (hasDerivAt_id' (0 : ℝ)).mul_const ‖v.val‖
  exact (hd.scomp 0 hf).congr_deriv (smul_inv_smul₀ (norm_ne_zero_iff.mpr h) v.val)

theorem body_support (hs : B.Strict) :
    ChristoffelMinkowski.Support.IsSupport (Approximation.body (fun u => B.s u.val))
      (fun u => B.s u.val) := by
  refine Approximation.isSupport_of_radius
    (fun u => (B.smooth u).differentiableAt (by simp)) B.positive ?_
  intro u v ho
  obtain ⟨r, hr, h⟩ := B.strict_hessian hs u v ho
  exact ⟨r, hr.le, h⟩

theorem embedding_contact (hs : B.Strict) (u : Directions n) : Embedding.Contact B.embedding u u :=
  fun v => ((B.body_support hs).inner_le (B.gauss_mem (B.body_support hs) v) u).trans_eq
    (B.gauss_normal u).symm

theorem embedding_support (hs : B.Strict) (u : Directions n) :
    Embedding.support B.embedding u = B.s u.val := by
  have : Nonempty (Directions n) := directions_nonempty _
  exact (Embedding.contact_value (B.embedding_contact hs u)).trans (B.gauss_normal u)

theorem embedding_outward (hs : B.Strict) : Embedding.Outward B.embedding id where
  supporting := B.embedding_contact hs
  width u := by
    rw [B.embedding_support hs, B.embedding_support hs]
    exact add_pos (B.positive u) (B.positive (-u))
  tangent := by
    intro u w hw
    let z : Tangent u := ⟨w, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
    obtain ⟨v, hv⟩ := (B.dGauss_bijective hs u).2 z
    obtain ⟨c, hc, hd⟩ := tangent_curve u v
    have hg : HasFDerivAt B.gauss (fderiv ℝ B.gauss u.val) (c 0).val := by
      rw [hc]
      exact ((B.gauss_smooth u).differentiableAt (by simp)).hasFDerivAt
    refine ⟨c, hc, (hg.comp_hasDerivAt (f := fun r => (c r).val) 0 hd).congr_deriv ?_⟩
    exact congrArg (fun y : Tangent u => y.val) hv

theorem embedding_injective (hs : B.Strict) : Function.Injective B.embedding := by
  have : Nonempty (Directions n) := directions_nonempty _
  intro u v he
  apply (B.embedding_outward hs).unique v u
  intro z
  rw [he]
  exact B.embedding_contact hs v z

theorem embedding_closed (hs : B.Strict) : IsClosedEmbedding B.embedding :=
  B.embedding.continuous.isClosedEmbedding (B.embedding_injective hs)

private theorem support_continuous : Continuous (fun u : Directions n => B.s u.val) :=
  continuous_iff_continuousAt.mpr fun u => (B.smooth u).continuousAt.comp
    (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem embedding_frontier (hs : B.Strict) :
    range B.embedding = frontier (Approximation.body (fun u => B.s u.val)) := by
  let s := fun u : Directions n => B.s u.val
  have hc : Continuous s := B.support_continuous
  apply Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    refine ⟨subset_closure (B.gauss_mem (B.body_support hs) u), fun hi => ?_⟩
    have h := (Approximation.mem_interior_iff hc).mp hi u
    exact (sub_pos.mp h).ne (B.gauss_normal u)
  · intro x hx
    have hz : x ∈ Approximation.body s :=
      (Approximation.compact_body hc).isClosed.closure_eq ▸ hx.1
    have hn := mt (Approximation.mem_interior_iff hc (z := x)).mpr hx.2
    push Not at hn
    obtain ⟨u, hu⟩ := hn
    have he : ⟪x, u.val⟫ = s u := le_antisymm (hz u) (sub_nonpos.mp hu)
    exact ⟨u, (B.eq_gauss (B.body_support hs) hz u he).symm⟩

theorem body_strictConvex (hs : B.Strict) :
    StrictConvex ℝ (Approximation.body (fun u => B.s u.val)) := by
  intro x hx y hy hne a b ha hb hab
  refine (Approximation.mem_interior_iff (B.support_continuous)).mpr ?_
  intro u
  rw [gap, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  apply sub_pos.mpr
  have hm : a * B.s u.val + b * B.s u.val = B.s u.val := by rw [← add_mul, hab, one_mul]
  rcases (hx u).eq_or_lt with he | hlt
  · have hlt : ⟪y,u.val⟫ < B.s u.val := (hy u).lt_of_ne fun hf =>
      hne ((B.eq_gauss (B.body_support hs) hx u he).trans (B.eq_gauss (B.body_support hs) hy u hf).symm)
    exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left he.le ha.le)
      (mul_lt_mul_of_pos_left hlt hb)).trans_eq hm
  · exact (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
      (mul_le_mul_of_nonneg_left (hy u) hb.le)).trans_eq hm

theorem embedding_density (hs : B.Strict) (k : ℕ) :
    Prescribed k (Embedding.support B.embedding) (fun u => pk k (B.radii u)) := by
  rw [funext (B.embedding_support hs)]
  exact fun u => ⟨_, ⟨hs u, B.principal u⟩, rfl⟩

/-- An elliptic solution determines a smooth closed embedding onto the
boundary of a strictly convex body. The normal at X(u) is u and the
principal radii are the eigenvalues of the differential of X. -/
theorem gauss_embedding {φ : Ambient n → ℝ} (hs : B.Strict) (hp : B.Solves k φ) :
    (∀ u : Directions n, ContDiffAt ℝ ∞ B.gauss u.val) ∧
    IsClosedEmbedding B.embedding ∧
    (∀ u, Function.Bijective (B.dGauss u)) ∧
    (∀ u i, B.dGauss u (Newton.basis B u i) = B.radii u i • Newton.basis B u i) ∧
    Embedding.Outward B.embedding id ∧
    StrictConvex ℝ (Approximation.body (fun u => B.s u.val)) ∧
    range B.embedding = frontier (Approximation.body (fun u => B.s u.val)) ∧
    Prescribed k (Embedding.support B.embedding) (fun u => φ u.val) := by
  refine ⟨B.gauss_smooth, B.embedding_closed hs, B.dGauss_bijective hs, B.dGauss_eigen,
    B.embedding_outward hs, B.body_strictConvex hs, B.embedding_frontier hs, ?_⟩
  rw [← funext hp]
  exact B.embedding_density hs k

end ChristoffelMinkowski.WeakLimit.Support
