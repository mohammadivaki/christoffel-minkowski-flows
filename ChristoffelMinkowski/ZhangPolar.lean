module

public import ChristoffelMinkowski.ZhangPolarHolder

/-!
# The boundary formulation of Zhang's openness statement

The class of origin-symmetric strictly convex bodies of class $C^{2,\alpha}_+$
can be specified either by the support function or by the gauge. The gauge is
the reciprocal of the radial function on the sphere and is a defining function
for the boundary, with positive Hessian on its tangent planes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}
variable {α C : ℝ} {K : ConvexBody (Ambient n)} {x y : Ambient n}

open Polar

theorem Admissible.polar (h : Admissible α K) (hα : 0 < α) (ha : α < 1)
    (hK : 0 ∈ interior (K : Set (Ambient n))) : Admissible α (K.polarBody hK) := by
  obtain ⟨hp, C, hf⟩ := h
  let L := K.polarBody hK
  let g := L.innerSupportFun
  have hg : Regular g := regular hK hf.toRegular hp
  have hq : Positive g := positive hK hf.toRegular hp
  refine ⟨hq, bound_of_holder_A hα ha hg hq ?_⟩
  let ψ := fun x => Continuation.unit (transform g x)
  have hn (u : Directions n) : transform g u.val ≠ 0 :=
    transform_ne (K.zero_mem_interior_polarBody hK) hg (dir_ne u)
  have hψ (u : Directions n) : ContDiffAt ℝ 1 ψ u.val :=
    ((Continuation.unit_smooth (hn u)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp _
      (transform_c1 hg (dir_ne u))
  have hψ' (u : Directions n) : ψ u.val ∈ sphere (0 : Ambient n) 1 :=
    Continuation.unit_mem (hn u)
  have hA : Holder α (fun u : Directions n => A K.innerSupportFun (transform g u.val)) := by
    refine ((holder_A hα ha hf).precomp hα ψ hψ hψ').congr fun u => ?_
    exact A_smul hf.toRegular (hn u) (inv_pos.mpr (norm_pos_iff.mpr (hn u)))
  have hi := hA.map ContinuousLinearMap.inverse
    (fun u => (A_invertible hf.toRegular hp (hn u)).contDiffAt_map_inverse)
  exact hi.congr fun u => (A_inverse hK hf.toRegular hp (dir_ne u)).symm

/-- Polarity preserves the class of admissible supports, with the same exponent. -/
theorem admissible_polar_iff (hα : 0 < α) (ha : α < 1)
    (hK : 0 ∈ interior (K : Set (Ambient n))) :
    Admissible α (K.polarBody hK) ↔ Admissible α K := by
  refine ⟨fun h => ?_, fun h => h.polar hα ha hK⟩
  simpa only [polarBody_polarBody] using
    h.polar hα ha (K.zero_mem_interior_polarBody hK)

/-- The regularity of the support is equivalent to that of the gauge. -/
theorem admissible_gauge_iff (hα : 0 < α) (ha : α < 1)
    (hK : 0 ∈ interior (K : Set (Ambient n))) :
    Admissible α K ↔ Positive (gauge (K : Set (Ambient n))) ∧
      ∃ C, Bound α C (gauge (K : Set (Ambient n))) := by
  rw [funext (K.gauge_eq_innerSupportFun_polarBody hK)]
  exact (admissible_polar_iff hα ha hK).symm

/-- The gauge is a regular defining function at each boundary point.
The last inequality is the positivity of the second fundamental form,
before division by the norm of the gradient. -/
theorem Admissible.gauge_frontier (h : Admissible α K) (hα : 0 < α) (ha : α < 1)
    (hK : 0 ∈ interior (K : Set (Ambient n))) (hx : x ∈ frontier (K : Set (Ambient n))) :
    gauge (K : Set (Ambient n)) x = 1 ∧ fderiv ℝ (gauge (K : Set (Ambient n))) x x = 1 ∧
      ∀ v : Ambient n, v ≠ 0 → fderiv ℝ (gauge (K : Set (Ambient n))) x v = 0 →
        0 < fderiv ℝ (fderiv ℝ (gauge (K : Set (Ambient n)))) x v v := by
  obtain ⟨hp, C, hf⟩ := (admissible_gauge_iff hα ha hK).mp h
  have he := (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hK)).mpr hx
  have hx' : x ≠ 0 := by
    rintro rfl
    simp at he
  refine ⟨he, (hf.toRegular.euler hx').trans he, fun v hv hd => ?_⟩
  have hh := A_pos hf.toRegular hp hx' v hv
  rw [quadratic hf.toRegular hx', he, one_mul, hd, zero_pow (by decide), add_zero,
    derivative_gradient hf.toRegular hx', ContinuousLinearMap.comp_apply] at hh
  exact hh.trans_eq toDual_symm_apply

end ChristoffelMinkowski.Zhang
