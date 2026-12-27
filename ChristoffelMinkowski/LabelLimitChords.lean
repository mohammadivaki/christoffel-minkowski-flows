module

public import ChristoffelMinkowski.LabelLimitSphere
import ChristoffelMinkowski.ShortInitial

/-!
# A lower bound for the distance between two moving normals

The derivatives of the velocity on the unit sphere control its
Lipschitz constant there. On a sufficiently late interval the change
of each chord is at most half its length at the start of the interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation
namespace Decay

variable {n : ℕ} {N : ℝ → Directions n → Directions n}
    {V : ℝ → Ambient n → Ambient n} {t : ℝ} {ν : Directions n → Directions n}

theorem sphere_lipschitz
    (hv : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (V t) u.val)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ j (V t) u.val‖ ≤ A * Real.exp (-c * t)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop, ∀ u v : Directions n,
      ‖V t u.val - V t v.val‖ ≤ A * Real.exp (-c * t) * ‖u.val - v.val‖ := by
  obtain ⟨c,A,hc,ha,h₀⟩ := hb 0
  obtain ⟨d,B,hd,hB,h₁⟩ := hb 1
  obtain ⟨D,hD⟩ := (compact_annulus n).exists_bound_of_continuousOn
    (f := fderiv ℝ unit) (fun _ hx =>
      ((unit_smooth (annulus_ne hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  let L := max A (B * |D|)
  have hl : 0 < L := lt_max_of_lt_left ha
  refine ⟨min c d,4 * L,lt_min hc hd,by positivity,?_⟩
  filter_upwards [h₀,h₁,eventually_gt_atTop 0] with t ht ht' ht₀ u v
  let g := V t ∘ unit
  let C := L * Real.exp (-min c d * t)
  have hc' : 0 ≤ C := mul_nonneg hl.le (Real.exp_pos _).le
  have hh (x : Ambient n) (hx : x ∈ annulus n) : ContDiffAt ℝ ∞ (V t) (unit x) :=
    hv t ht₀ ⟨_,unit_mem (annulus_ne hx)⟩
  have hs (x) (hx : x ∈ annulus n) : DifferentiableAt ℝ g x :=
    ((hh x hx).comp x (unit_smooth (annulus_ne hx))).differentiableAt (by simp)
  have h₀' (x) (hx : x ∈ annulus n) : ‖g x‖ ≤ C := by
    have hu := ht ⟨_,unit_mem (annulus_ne hx)⟩
    rw [norm_iteratedFDeriv_zero] at hu
    exact hu.trans (weaken ht₀.le ha.le (le_max_left _ _) (min_le_left _ _))
  have h₁' (x) (hx : x ∈ annulus n) : ‖fderiv ℝ g x‖ ≤ C := by
    have hu := ht' ⟨_,unit_mem (annulus_ne hx)⟩
    rw [norm_iteratedFDeriv_one] at hu
    unfold g
    rw [fderiv_comp _ ((hh x hx).differentiableAt (by simp))
      ((unit_smooth (annulus_ne hx)).differentiableAt (by simp))]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hu
      ((hD x hx).trans (le_abs_self D)) (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_right_comm]
    exact weaken ht₀.le (by positivity) (le_max_right _ _) (min_le_right _ _)
  have h := Short.belt_lip hc' hs h₀' h₁' u v
  have he (y : Directions n) : g y.val = V t y.val := by simp [g,unit]
  rw [he,he,dist_eq_norm,show dist u v = ‖u.val - v.val‖ from dist_eq_norm u.val v.val] at h
  rw [mul_assoc (4:ℝ) L]
  exact h


theorem late_chords
    (hv : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (V t) u.val)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ j (V t) u.val‖ ≤ A * Real.exp (-c * t))
    (he : ∀ t > 0, ∀ y, HasDerivAt (fun s => (N s y).val) (V t (N t y).val) t) :
    ∃ s > 0, ∀ t ≥ s, ∀ u v : Directions n,
      ‖(N s u).val - (N s v).val‖ ≤ 2 * ‖(N t u).val - (N t v).val‖ := by
  obtain ⟨c,A,hc,ha,hl⟩ := sphere_lipschitz hv hb
  let X := fun r (p : Directions n × Directions n) => (N r p.1).val - (N r p.2).val
  let Y := fun r (p : Directions n × Directions n) =>
    V r (N r p.1).val - V r (N r p.2).val
  have hd : ∀ᶠ t in atTop, ∀ p ∈ (univ : Set (Directions n × Directions n)),
      HasDerivAt (fun r => X r p) (Y t p) t ∧
        ‖Y t p‖ ≤ A * Real.exp (-c * t) * (0 + ‖X t p‖) := by
    filter_upwards [hl,eventually_gt_atTop 0] with t ht ht₀ p _
    rw [zero_add]
    exact ⟨(he t ht₀ p.1).sub (he t ht₀ p.2),ht _ _⟩
  obtain ⟨s,hs,h⟩ := late_bound hc ha.le le_rfl hd
  refine ⟨s,hs,?_⟩
  intro t ht u v
  have hh := h t ht (u,v) (mem_univ _)
  have hn := norm_sub_norm_le (X s (u,v)) (X t (u,v))
  rw [norm_sub_rev (X s (u,v)) (X t (u,v))] at hn
  change ‖X s (u,v)‖ ≤ 2 * ‖X t (u,v)‖
  linarith

theorem limit_chords
    (hv : ∀ t > 0, ∀ u : Directions n, ContDiffAt ℝ ∞ (V t) u.val)
    (hb : ∀ j : ℕ, ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ t in atTop,
      ∀ u : Directions n, ‖iteratedFDeriv ℝ j (V t) u.val‖ ≤ A * Real.exp (-c * t))
    (he : ∀ t > 0, ∀ y, HasDerivAt (fun s => (N s y).val) (V t (N t y).val) t)
    (hν : TendstoUniformlyOn (fun t => extend (N t)) (extend ν) atTop (tube n)) :
    ∃ s > 0, ∀ u v : Directions n,
      ‖(N s u).val - (N s v).val‖ ≤ 2 * ‖(ν u).val - (ν v).val‖ := by
  obtain ⟨s,hs,h⟩ := late_chords hv hb he
  refine ⟨s,hs,?_⟩
  intro u v
  have ht (x : Directions n) : Tendsto (fun r => (N r x).val) atTop (𝓝 (ν x).val) := by
    simpa only [on_direction] using hν.tendsto_at (tube_sphere _ x.prop)
  exact ge_of_tendsto (((ht u).sub (ht v)).norm.const_mul 2)
    ((eventually_ge_atTop s).mono fun _ ht => h _ ht u v)

end Decay

end ChristoffelMinkowski.LabelFlow
