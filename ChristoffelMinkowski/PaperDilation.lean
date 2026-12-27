module

public import ChristoffelMinkowski.PaperConservation

/-!
# A single dilation of the centered embeddings

The factor in (6.6) is constant. Homogeneity of pₖ determines
the dilation that solves (1.1) with the original right hand side.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

variable {n k : ℕ} {Y L : C(Directions n, Ambient n)} {a γ : ℝ}
    {X : Motion n} {φ : Directions n → ℝ} {y u : Directions n}

theorem scale_contact (ha : 0 < a) (hc : Embedding.Contact Y u y) :
    Embedding.Contact (a • Y) u y := by
  intro z
  simp only [smul_apply,real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hc z) ha.le

theorem scale_support (ha : 0 < a) (Y : C(Directions n, Ambient n)) :
    ⇑(Embedding.support (a • Y)) = fun u => a * Embedding.support Y u := by
  have := directions_nonempty n
  funext u
  obtain ⟨y,hy⟩ := (Embedding.support_max Y u).1
  have h : Embedding.Contact Y u y := fun z =>
    ((Embedding.support_max Y u).2 (mem_range_self z)).trans_eq hy.symm
  rw [Embedding.contact_value (scale_contact ha h),Embedding.contact_value h,
    smul_apply,real_inner_smul_left]

theorem scale_hypersurface (ha : 0 < a) (h : InitialHypersurface Y) :
    InitialHypersurface (a • Y) := by
  have hi := h.strictInitial
  refine StrictInitial.initialHypersurface ⟨?_,?_,?_,?_⟩
  · intro y z he
    exact hi.injective (smul_right_injective _ ha.ne' he)
  · obtain ⟨Z,hZ⟩ := hi.immersion
    refine ⟨fun x => a • Z x,fun v => ⟨?_,(hZ v).2.1.const_smul a,?_⟩⟩
    · simp only [(hZ v).1,smul_apply]
    · rw [fderiv_fun_const_smul ((hZ v).2.1.differentiableAt (by simp))]
      exact fun _ hx _ hy he => (hZ v).2.2 hx hy (smul_right_injective _ ha.ne' he)
  · intro y
    obtain ⟨u,hu⟩ := hi.supporting y
    exact ⟨u,scale_contact ha hu⟩
  · intro u
    obtain ⟨r,hr⟩ := hi.radii u
    rw [scale_support ha]
    exact ⟨_,hr.scale ha⟩

theorem original_density_iff (hp : ∀ u, 0 < φ u)
    (he : Prescribed k (Embedding.support L) (fun u => γ * φ u)) :
    Prescribed k (Embedding.support L) φ ↔ γ = 1 := by
  constructor
  · intro h
    obtain ⟨u⟩ := directions_nonempty n
    exact mul_right_cancel₀ (hp u).ne'
      ((congrFun (he.density_unique h) u).trans (one_mul _).symm)
  · rintro rfl
    simpa using he

theorem scaled_density (hk : 0 < k) (hg : 0 < γ)
    (he : Prescribed k (Embedding.support L) (fun u => γ * φ u)) :
    Prescribed k (Embedding.support (γ ^ (-(1:ℝ)/k) • L)) φ := by
  rw [scale_support (Real.rpow_pos_of_pos hg _)]
  exact he.normalize hk hg

/-- Smooth convergence in the parametrization of the initial embedding. -/
def CenteredLimit (X : Motion n) (L : C(Directions n, Ambient n)) (a : ℝ) : Prop :=
  ∀ m : ℕ, TendstoUniformlyOn
    (fun t : Time => iteratedFDeriv ℝ m (fun x =>
      a • (X t (directionOf x) - centroid (enclosed (X t)))))
    (iteratedFDeriv ℝ m (fun x => L (directionOf x))) atTop (sphere (0 : Ambient n) 1)

theorem scale_limit (ha : 0 < a) (hx : ∀ t, InitialHypersurface (X t))
    (hl : InitialHypersurface L) (ht : CenteredLimit X L 1) : CenteredLimit X (a • L) a := by
  intro m
  have hf (t) (x) (hx' : x ∈ sphere (0 : Ambient n) 1) :
      ContDiffAt ℝ ∞ (fun w => X t (directionOf w) - centroid (enclosed (X t))) x :=
    (InitialHypersurface.radial_smooth (hx t).strictInitial.immersion ⟨x,hx'⟩).sub contDiffAt_const
  have hg (x) (hx' : x ∈ sphere (0 : Ambient n) 1) :
      ContDiffAt ℝ ∞ (fun w => L (directionOf w)) x :=
    InitialHypersurface.radial_smooth hl.strictInitial.immersion ⟨x,hx'⟩
  have h := ht m
  simp only [one_smul] at h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/a) (div_pos hε ha)] with t ht x hx'
  simp only [smul_apply]
  rw [iteratedFDeriv_const_smul_apply' ((hf t x hx').of_le (by simp)),
    iteratedFDeriv_const_smul_apply' ((hg x hx').of_le (by simp)),dist_eq_norm,
    ← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm]
  exact (lt_div_iff₀' ha).mp (ht x hx')

end ChristoffelMinkowski.Paper
