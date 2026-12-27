module

public import ChristoffelMinkowski.ZhangKernelBody
public import ChristoffelMinkowski.ZhangSchauderHom
public import PaperLib.Geometry.Convex.Polar

/-!
# Support functions, gauges and contact under polarity

Write $f=h_K$ and $g=h_{K^\circ}$. The gauge identity gives the radial
parametrization $u\mapsto u/g(u)$. At a smooth support point the map
$x\mapsto f(x)\nabla f(x)$ exchanges the supporting direction with the
contact point, rescaled so that $g(f(x)\nabla f(x))=f(x)$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}
variable {α C : ℝ} {K : ConvexBody (Ambient n)} {x y : Ambient n}

/-- The geometric class in the local prescription problem, in terms of support functions. -/
def Admissible (α : ℝ) (K : ConvexBody (Ambient n)) : Prop :=
  Positive K.innerSupportFun ∧ ∃ C, Bound α C K.innerSupportFun

/-- Parametrization of the boundary by the rays from the origin. -/
def radial (K : ConvexBody (Ambient n)) (hK : 0 ∈ interior (K : Set (Ambient n)))
    (u : Directions n) : Ambient n :=
  ((K.polarBody hK).innerSupportFun u.val)⁻¹ • u.val

theorem range_radial_eq_frontier (hK : 0 ∈ interior (K : Set (Ambient n))) :
    range (radial K hK) = frontier (K : Set (Ambient n)) := by
  let L := K.polarBody hK
  have he (z : Ambient n) : L.innerSupportFun z = 1 ↔ z ∈ frontier (K : Set (Ambient n)) := by
    rw [← K.gauge_eq_innerSupportFun_polarBody hK z]
    exact gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hK)
  ext z
  rw [← he]
  constructor
  · rintro ⟨u, rfl⟩
    have hu : 0 < L.innerSupportFun u.val :=
      (innerSupportFun_pos_iff (K.zero_mem_interior_polarBody hK)).mpr (dir_ne u)
    exact (L.innerSupportFun_smul_of_nonneg _ (inv_pos.mpr hu).le).trans (inv_mul_cancel₀ hu.ne')
  intro hz
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hz
  let u : Directions n := ⟨_, Continuation.unit_mem hn⟩
  have hu : L.innerSupportFun u.val = ‖z‖⁻¹ := by
    exact (L.innerSupportFun_smul_of_nonneg z (inv_nonneg.mpr (norm_nonneg z))).trans
      (by rw [hz, mul_one])
  refine ⟨u, ?_⟩
  change (L.innerSupportFun u.val)⁻¹ • u.val = z
  rw [hu, inv_inv]
  exact Cone.norm_unit hn

namespace Polar

/-- The gradient of $f^2/2$. -/
def transform (f : Ambient n → ℝ) (x : Ambient n) := f x • gradient f x

theorem transform_smul (hf : Regular f) (hx : x ≠ 0) {a : ℝ} (ha : 0 < a) :
    transform f (a • x) = a • transform f x := by
  rw [transform, hf.hom a ha.le, gradient_smul_of_pos hf.c2_on hf.homogeneous hx ha,
    mul_smul, transform]

theorem symmetric (hK : 0 ∈ interior (K : Set (Ambient n))) (hs : K.IsOriginSymmetric) :
    (K.polarBody hK).IsOriginSymmetric := by
  apply isOriginSymmetric_iff.mpr
  intro y hy
  refine mem_polarBody.mpr fun x hx => ?_
  simpa only [inner_neg_right, inner_neg_left] using mem_polarBody.mp hy (-x) (hs.neg_mem hx)

theorem normalized_mem (hK : 0 ∈ interior (K : Set (Ambient n))) (hx : x ≠ 0) :
    (K.innerSupportFun x)⁻¹ • x ∈ K.polarBody hK := by
  refine mem_polarBody.mpr fun z hz => ?_
  rw [real_inner_smul_right, inv_mul_le_iff₀ ((innerSupportFun_pos_iff hK).mpr hx), mul_one]
  exact inner_le_innerSupportFun _ hz

theorem contact_gradient (hd : DifferentiableAt ℝ K.innerSupportFun x)
    (hy : y ∈ K) (he : ⟪y,x⟫ = K.innerSupportFun x) :
    gradient K.innerSupportFun x = y := by
  let L : Ambient n →L[ℝ] ℝ := toDual ℝ _ y
  have hm : IsLocalMin (K.innerSupportFun - (L : Ambient n → ℝ)) x := by
    refine Eventually.of_forall fun z => ?_
    change K.innerSupportFun x - ⟪y,x⟫ ≤ K.innerSupportFun z - ⟪y,z⟫
    rw [he, sub_self]
    exact sub_nonneg.mpr (inner_le_innerSupportFun _ hy)
  have heq := hm.fderiv_eq_zero
  rw [fderiv_sub hd L.differentiableAt, L.hasFDerivAt.fderiv, sub_eq_zero] at heq
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, heq]
  rfl

theorem gradient_mem (hf : Regular K.innerSupportFun) (hx : x ≠ 0) :
    gradient K.innerSupportFun x ∈ K := by
  obtain ⟨z, hz, he⟩ := K.exists_mem_inner_eq_innerSupportFun x
  rwa [contact_gradient ((hf.c2 x hx).differentiableAt two_ne_zero) hz he]

theorem pairing (hK : 0 ∈ interior (K : Set (Ambient n))) (hf : Regular K.innerSupportFun)
    (hx : x ≠ 0) : ⟪(K.innerSupportFun x)⁻¹ • x, transform K.innerSupportFun x⟫ =
      K.innerSupportFun x := by
  have hp := (innerSupportFun_pos_iff hK).mpr hx
  rw [transform, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm _ x, inner_gradient_self_eq hf.c2_on hf.homogeneous hx,
    inv_mul_cancel_left₀ hp.ne']

theorem value (hK : 0 ∈ interior (K : Set (Ambient n))) (hf : Regular K.innerSupportFun)
    (hx : x ≠ 0) :
    (K.polarBody hK).innerSupportFun (transform K.innerSupportFun x) = K.innerSupportFun x := by
  apply le_antisymm
  · apply innerSupportFun_le_iff.mpr
    intro z hz
    rw [transform, real_inner_smul_right, real_inner_comm]
    exact mul_le_of_le_one_right ((innerSupportFun_pos_iff hK).mpr hx).le
      (mem_polarBody.mp hz _ (gradient_mem hf hx))
  · exact (pairing hK hf hx).ge.trans (inner_le_innerSupportFun _ (normalized_mem hK hx))

theorem transform_ne (hK : 0 ∈ interior (K : Set (Ambient n)))
    (hf : Regular K.innerSupportFun) (hx : x ≠ 0) : transform K.innerSupportFun x ≠ 0 :=
  (innerSupportFun_pos_iff (K.zero_mem_interior_polarBody hK)).mp
    ((innerSupportFun_pos_iff hK).mpr hx |>.trans_eq (value hK hf hx).symm)

theorem inverse (hK : 0 ∈ interior (K : Set (Ambient n))) (hf : Regular K.innerSupportFun)
    (hx : x ≠ 0) (hd : DifferentiableAt ℝ (K.polarBody hK).innerSupportFun
      (transform K.innerSupportFun x)) :
    transform (K.polarBody hK).innerSupportFun (transform K.innerSupportFun x) = x := by
  have he := (pairing hK hf hx).trans (value hK hf hx).symm
  rw [transform, value hK hf hx,
    contact_gradient hd (normalized_mem hK hx) he,
    smul_inv_smul₀ ((innerSupportFun_pos_iff hK).mpr hx).ne']

theorem onto (hK : 0 ∈ interior (K : Set (Ambient n))) (hf : Regular K.innerSupportFun)
    (hy : y ≠ 0) : ∃ x ≠ 0, transform K.innerSupportFun x = y := by
  let L := K.polarBody hK
  have hL : 0 ∈ interior (L : Set (Ambient n)) := K.zero_mem_interior_polarBody hK
  have hp := (innerSupportFun_pos_iff hL).mpr hy
  obtain ⟨b,hb,he⟩ := L.exists_mem_inner_eq_innerSupportFun y
  have hb' : b ≠ 0 := by
    rintro rfl
    exact hp.ne (by simpa using he)
  have ha : (L.innerSupportFun y)⁻¹ • y ∈ K := by
    have ha := normalized_mem hL hy
    rwa [K.polarBody_polarBody hK] at ha
  have hab : ⟪(L.innerSupportFun y)⁻¹ • y,b⟫ = 1 := by
    rw [real_inner_smul_left, real_inner_comm, he, inv_mul_cancel₀ hp.ne']
  have hb₁ : K.innerSupportFun b = 1 :=
    le_antisymm (innerSupportFun_le_iff.mpr (mem_polarBody.mp hb))
      (hab.ge.trans (inner_le_innerSupportFun _ ha))
  have hg := contact_gradient ((hf.c2 b hb').differentiableAt two_ne_zero) ha (hab.trans hb₁.symm)
  refine ⟨L.innerSupportFun y • b, smul_ne_zero hp.ne' hb', ?_⟩
  rw [transform_smul hf hb' hp, transform, hb₁, hg, one_smul, smul_inv_smul₀ hp.ne']

end Polar
end ChristoffelMinkowski.Zhang
