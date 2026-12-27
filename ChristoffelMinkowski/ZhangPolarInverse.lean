module

public import ChristoffelMinkowski.ZhangPolarHessian

/-!
# The dual support and its second derivatives

Local inversion of $x\mapsto f(x)\nabla f(x)$ first proves that the polar
support $g$ is differentiable. The contact identity then identifies the
inverse with $y\mapsto g(y)\nabla g(y)$. Thus $g$ is twice continuously
differentiable and the Hessians of the two squared supports are inverse
to each other at corresponding points.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}
variable {α C : ℝ} {K : ConvexBody (Ambient n)} {x y : Ambient n}

namespace Polar

variable (hK : 0 ∈ interior (K : Set (Ambient n)))
    (hf : Regular K.innerSupportFun) (hp : Positive K.innerSupportFun)

include hK hf hp in
theorem local_inverse (hy : y ≠ 0) :
    ∃ q : Ambient n → Ambient n, ContDiffAt ℝ 1 q y ∧
      ∀ᶠ z in 𝓝 y, q z ≠ 0 ∧ transform K.innerSupportFun (q z) = z := by
  obtain ⟨x, hx, rfl⟩ := onto hK hf hy
  obtain ⟨e, he⟩ := A_invertible hf hp hx
  have hc := transform_c1 hf hx
  have hd : HasFDerivAt (transform K.innerSupportFun) (e : Ambient n →L[ℝ] Ambient n) x := by
    rw [he]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  have hh := hc.to_localInverse hd one_ne_zero
  have he' := hc.localInverse_apply_image hd one_ne_zero
  exact ⟨_, hh, (hh.continuousAt.eventually_ne (fun e => hx (he'.symm.trans e))).and
    (hc.hasStrictFDerivAt hd one_ne_zero).eventually_right_inverse⟩

include hf hp in
theorem support_c1 (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (K.polarBody hK).innerSupportFun y := by
  obtain ⟨q, hq, he⟩ := local_inverse hK hf hp hy
  have hd := ((hf.c2 _ he.self_of_nhds.1).of_le (by simp : (1 : ℕ∞ω) ≤ 2)).comp y hq
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with z hz
  exact (congrArg (K.polarBody hK).innerSupportFun hz.2.symm).trans (value hK hf hz.1)

include hf hp in
theorem gradient_polar_c1 (hy : y ≠ 0) :
    ContDiffAt ℝ 1 (gradient (K.polarBody hK).innerSupportFun) y := by
  obtain ⟨q, hq, he⟩ := local_inverse hK hf hp hy
  have hp' := (innerSupportFun_pos_iff (K.zero_mem_interior_polarBody hK)).mpr hy
  have hc := ((support_c1 hK hf hp hy).inv hp'.ne').smul hq
  apply hc.congr_of_eventuallyEq
  filter_upwards [he, eventually_ne_nhds hy] with z hz hz'
  have hd := (support_c1 hK hf hp (transform_ne hK hf hz.1)).differentiableAt one_ne_zero
  have hi := inverse hK hf hz.1 hd
  rw [hz.2] at hi
  change _ = ((K.polarBody hK).innerSupportFun z)⁻¹ • q z
  rw [← hi, transform, inv_smul_smul₀
    ((innerSupportFun_pos_iff (K.zero_mem_interior_polarBody hK)).mpr hz').ne']

include hf hp in
theorem regular : Regular (K.polarBody hK).innerSupportFun := by
  refine ⟨(symmetric hK hf.origin_symmetric).innerSupportFun_neg,
    fun a ha x => (K.polarBody hK).innerSupportFun_smul_of_nonneg x ha, fun y hy => ?_⟩
  have hc := (riesz n).toContinuousLinearMap.contDiff.contDiffAt.comp y
    (gradient_polar_c1 hK hf hp hy)
  have he : (riesz n).toContinuousLinearMap ∘ gradient (K.polarBody hK).innerSupportFun =
      fderiv ℝ (K.polarBody hK).innerSupportFun :=
    funext fun _ => (riesz n).apply_symm_apply _
  rw [he] at hc
  exact (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mpr
    ⟨_, ⟨{z | z ≠ 0}, eventually_ne_nhds hy, fun z hz =>
      ((support_c1 hK hf hp hz).differentiableAt one_ne_zero).hasFDerivAt⟩, hc⟩

include hf hp in
theorem inverse_polar (hy : y ≠ 0) :
    transform K.innerSupportFun (transform (K.polarBody hK).innerSupportFun y) = y := by
  obtain ⟨x, hx, rfl⟩ := onto hK hf hy
  rw [inverse hK hf hx ((support_c1 hK hf hp (transform_ne hK hf hx)).differentiableAt
    one_ne_zero)]

include hf hp in
theorem A_comp (hy : y ≠ 0) (v : Ambient n) :
    A K.innerSupportFun (transform (K.polarBody hK).innerSupportFun y)
      (A (K.polarBody hK).innerSupportFun y v) = v := by
  have hg := regular hK hf hp
  have hx := transform_ne (K.zero_mem_interior_polarBody hK) hg hy
  have hd := ((transform_c1 hf hx).differentiableAt one_ne_zero).hasFDerivAt.comp y
    ((transform_c1 hg hy).differentiableAt one_ne_zero).hasFDerivAt
  have he : transform K.innerSupportFun ∘ transform (K.polarBody hK).innerSupportFun =ᶠ[𝓝 y] id :=
    (eventually_ne_nhds hy).mono fun _ hz => inverse_polar hK hf hp hz
  exact DFunLike.congr_fun (hd.unique ((hasFDerivAt_id y).congr_of_eventuallyEq he)) v

include hf hp in
theorem A_inverse (hy : y ≠ 0) :
    A (K.polarBody hK).innerSupportFun y =
      (A K.innerSupportFun (transform (K.polarBody hK).innerSupportFun y)).inverse := by
  have hx := transform_ne (K.zero_mem_interior_polarBody hK) (regular hK hf hp) hy
  apply ContinuousLinearMap.ext
  intro v
  exact ((A_invertible hf hp hx).inverse_apply_eq.mpr (A_comp hK hf hp hy v).symm).symm

include hf hp in
theorem positive : Positive (K.polarBody hK).innerSupportFun := by
  have hg := regular hK hf hp
  have hL := K.zero_mem_interior_polarBody hK
  refine positive_of_A hg (fun u => (innerSupportFun_pos_iff hL).mpr (dir_ne u)) ?_
  intro u v hv
  have h := A_comp hK hf hp (dir_ne u) v
  have hw : A (K.polarBody hK).innerSupportFun u.val v ≠ 0 := by
    intro hh
    rw [hh, map_zero] at h
    exact hv h.symm
  have he := A_pos hf hp (transform_ne hL hg (dir_ne u)) _ hw
  rwa [h, real_inner_comm] at he

end Polar
end ChristoffelMinkowski.Zhang
