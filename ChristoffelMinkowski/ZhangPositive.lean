module

public import ChristoffelMinkowski.ZhangAlgebra

/-!
# Positivity under perturbations of a support
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

theorem Regular.cont_value (hf : Regular f) :
    Continuous (fun u : Directions n => f u.val) :=
  continuous_iff_continuousAt.mpr fun u => (hf.diff u).continuousAt.comp
    (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem Regular.cont_first (hf : Regular f) :
    Continuous (fun u : Directions n => fderiv ℝ f u.val) :=
  continuous_iff_continuousAt.mpr fun u => (hf.dsnd u).continuousAt.comp
    (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem Regular.cont_second (hf : Regular f) :
    Continuous (fun u : Directions n => fderiv ℝ (fderiv ℝ f) u.val) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  exact (((hf.at_dir u).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
    (by simp)).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt

theorem Regular.cont_matrix (hf : Regular f) :
    Continuous (fun u : Directions n => hessianMatrix f u.val) := by
  apply continuous_matrix
  intro i j
  simp only [hessianMatrix_apply]
  exact (hf.cont_second.clm_apply continuous_const).clm_apply continuous_const

theorem Regular.cont_P (hf : Regular f) (k : ℕ) : Continuous (P k f) :=
  (Hessian.density_smooth k).continuous.comp hf.cont_matrix

theorem unit_pairs_compact (n : ℕ) :
    IsCompact {a : Directions n × Directions n | ⟪a.1.val,a.2.val⟫ = 0} :=
  (isClosed_eq ((continuous_subtypeVal.comp continuous_fst).inner
    (continuous_subtypeVal.comp continuous_snd)) continuous_const).isCompact

theorem Regular.second_dir (hf : Regular f) :
    Continuous (fun a : Directions n × Directions n =>
      fderiv ℝ (fderiv ℝ f) a.1.val a.2.val a.2.val) := by
  have hv : Continuous (fun a : Directions n × Directions n => a.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact ((hf.cont_second.comp continuous_fst).clm_apply hv).clm_apply hv

theorem Positive.margin (hp : Positive f) (hf : Regular f) :
    ∃ δ > 0, (∀ u : Directions n, δ ≤ f u.val) ∧
      ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 →
        δ ≤ fderiv ℝ (fderiv ℝ f) u.val v.val v.val := by
  obtain ⟨a,ha,ha'⟩ := isCompact_univ.exists_forall_le' hf.cont_value.continuousOn
    (fun u _ => hp.value u)
  obtain ⟨b,hb,hb'⟩ := (unit_pairs_compact n).exists_forall_le' hf.second_dir.continuousOn
    (fun a ha => hp.tangent _ _ ha)
  exact ⟨min a b,lt_min ha hb,fun u => (min_le_left _ _).trans (ha' u (mem_univ _)),
    fun u v h => (min_le_right _ _).trans (hb' (u,v) h)⟩

theorem positive_near (_hn : 0 < n) (hf : Regular f) (hp : Positive f) (hg : Regular g) :
    ∀ᶠ t : ℝ in 𝓝 0, Positive (f + t • g) := by
  have hv : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set (Directions n)), 0 < f u.val + t * g u.val := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    have hc : Continuous (fun p : ℝ × Directions n => f p.2.val + p.1 * g p.2.val) :=
      (hf.cont_value.comp continuous_snd).add (continuous_fst.mul (hg.cont_value.comp continuous_snd))
    exact (hc.tendsto (0,u)).eventually_const_lt (by simpa using hp.value u)
  let r := fun (h : Ambient n → ℝ) (a : Directions n × Directions n) =>
    fderiv ℝ (fderiv ℝ h) a.1.val a.2.val a.2.val
  have hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ a ∈ {a : Directions n × Directions n | ⟪a.1.val,a.2.val⟫ = 0},
      0 < r f a + t * r g a := by
    apply (unit_pairs_compact n).eventually_forall_of_forall_eventually
    intro a ha
    have hc : Continuous (fun p : ℝ × Directions n × Directions n =>
        r f p.2 + p.1 * r g p.2) :=
      (hf.second_dir.comp continuous_snd).add (continuous_fst.mul (hg.second_dir.comp continuous_snd))
    exact (hc.tendsto (0,a)).eventually_const_lt (by simpa [r] using hp.tangent a.1 a.2 ha)
  filter_upwards [hv,hr] with t ht ht'
  refine ⟨fun u => ht u (mem_univ _),fun u v h => ?_⟩
  rw [second_add hf (hg.smul t),second_smul hg]
  exact ht' (u,v) h

end ChristoffelMinkowski.Zhang
