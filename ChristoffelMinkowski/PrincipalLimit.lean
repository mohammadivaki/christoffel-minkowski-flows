module

public import ChristoffelMinkowski.GlobalFlow
public import ChristoffelMinkowski.Compactness
public import ChristoffelMinkowski.FrameLimit
public import ChristoffelMinkowski.RadiusLimit

/-!
# Convergence of the principal radii under smooth convergence
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.WeakLimit
open Homotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n k : ℕ} {φ : E → ℝ}

/-- The ordered radii at a fixed normal converge under smooth convergence
of the supports. The principal directions need not depend continuously on
the normal, even on one of the approximating hypersurfaces. -/
theorem limit_at_normal (A : ℕ → Support E n) (h : SmoothLimit (fun j => (A j).s) φ)
    (u : Sphere E) (hd : ContDiffAt ℝ ∞ φ u.val) :
    ∃ (q : Fin n → ℝ) (b : OrthonormalBasis (Fin n) ℝ (ℝ ∙ u.val)ᗮ),
      Monotone q ∧ Tendsto (fun j => (A j).radii u) atTop (𝓝 q) ∧
        ∀ (v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0), HasRadius u v ho (fun x => φ x.val)
          (∑ i, q i * ⟪b i, tangent u v ho⟫ ^ 2) := by
  choose e he using fun j => (A j).principal u
  let V := (ℝ ∙ u.val)ᗮ
  let g : V → ℝ := fun w => radius φ u w.val
  have hc : Continuous g := (continuous_radius φ u).comp continuous_subtypeVal
  have ht : TendstoUniformlyOn
      (fun j (w : V) => ∑ i, (A j).radii u i * ⟪e j i, w⟫ ^ 2) g atTop (sphere (0 : V) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.radius_uniform u) ε hε] with j hj
    intro w hw
    let v : Sphere E := ⟨w.val, by
      rw [mem_sphere, dist_zero_right]
      exact norm_eq_of_mem_sphere (⟨w, hw⟩ : ↥(sphere (0 : V) 1))⟩
    have ho := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
    have hv := Spherical.radius_unique (hasRadius_ambient u v ho ((A j).smooth u)) (he j v ho)
    have H := hj v.val v.prop
    rw [hv] at H
    exact H
  obtain ⟨q, b, hm, ht', hq⟩ :=
    frame_limit e _ (fun j => (A j).ordered u) g hc ht
  refine ⟨q, b, hm, ht', fun v ho => ?_⟩
  rw [← hq (tangent u v ho) (norm_eq_of_mem_sphere v)]
  exact hasRadius_ambient u v ho hd


end ChristoffelMinkowski.WeakLimit
