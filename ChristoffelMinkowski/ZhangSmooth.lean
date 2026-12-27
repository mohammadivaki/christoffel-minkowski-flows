module

public import ChristoffelMinkowski.ZhangPositive

/-!
# Hölder bounds on smooth functions
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

abbrev Form (n : ℕ) := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ

def coordinates (n : ℕ) : Form n →L[ℝ] Mat n :=
  {
    toFun := fun h => Matrix.of fun i j =>
      h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl
    cont := by
      apply continuous_matrix
      intro i j
      exact (continuous_id.clm_apply continuous_const).clm_apply continuous_const }

theorem coordinates_hess (f : Ambient n → ℝ) (x : Ambient n) :
    coordinates n (fderiv ℝ (fderiv ℝ f) x) = hessianMatrix f x := by
  ext i j
  rw [hessianMatrix_apply]
  rfl

theorem compact_lip {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {F' : E → F}
    (hc : IsCompact s) (hd : ∀ x ∈ s, ContDiffAt ℝ 1 F' x) :
    ∃ L, LipschitzOnWith L F' s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  intro x hx
  obtain ⟨B,U,hU,h⟩ := (hd x hx).exists_lipschitzOnWith
  exact ⟨B,U,mem_nhdsWithin_of_mem_nhds hU,h⟩

theorem chord (u v : Directions n) (hα : 0 < α) (ha : α < 1) :
    ‖u.val - v.val‖ ≤ 2 * ‖u.val - v.val‖ ^ α := by
  by_cases h : ‖u.val - v.val‖ ≤ 1
  · have hh := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) h hα.le ha.le
    rw [Real.rpow_one] at hh
    exact hh.trans (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) (by norm_num))
  · have hh : ‖u.val - v.val‖ ≤ 2 := (norm_sub_le _ _).trans (by simp; norm_num)
    exact hh.trans (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow (le_of_not_ge h) hα.le))

theorem bound_of_smooth (h : Regular f) (hs : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x)
    (hα : 0 < α) (ha : α < 1) : ∃ C, Bound α C f := by
  obtain ⟨L,hL⟩ := compact_lip (F' := hessianMatrix f) (isCompact_sphere (0 : Ambient n) 1) (by
    intro x hx
    have hh := ((hs x (dir_ne ⟨x,hx⟩)).fderiv_right (m := ∞) (by simp)).fderiv_right
      (m := 1) (by simp)
    have he : hessianMatrix f = coordinates n ∘ fderiv ℝ (fderiv ℝ f) :=
      funext fun _ => (coordinates_hess _ _).symm
    rw [he]
    exact (coordinates n).contDiff.contDiffAt.comp x hh)
  obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont_value.continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont_first.continuousOn
  obtain ⟨c,hc⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont_matrix.continuousOn
  refine ⟨max (max a b) (max c ((L:ℝ)*2)), h,
    fun u => (ha u (mem_univ _)).trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun u => (hb u (mem_univ _)).trans ((le_max_right _ _).trans (le_max_left _ _)),
    fun u => (hc u (mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro u v
  refine (hL.norm_sub_le u.prop v.prop).trans ?_
  refine (mul_le_mul_of_nonneg_left (chord u v hα ‹α < 1›) L.coe_nonneg).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
    (Real.rpow_nonneg (norm_nonneg _) _)

end ChristoffelMinkowski.Zhang
