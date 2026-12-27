module

public import ChristoffelMinkowski.ZhangPolar

/-!
# A boundary criterion for the class in Zhang's theorem

Let $g$ be the gauge of a body containing the origin in its interior.
We specify regularity only at points of the level set $g=1$. The second
fundamental form is positive there if $D^2g$ is positive on the kernel of
$Dg$. Homogeneity transports the Hölder estimate between this level set
and the unit sphere.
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

/-- Symmetry and $C^{2,\alpha}_+$ regularity of the boundary, expressed by
the gauge at the boundary points. -/
structure GaugeBoundary (α : ℝ) (K : ConvexBody (Ambient n)) : Prop where
  symmetric : K.IsOriginSymmetric
  inside : 0 ∈ interior (K : Set (Ambient n))
  c2 : ∀ x ∈ frontier (K : Set (Ambient n)), ContDiffAt ℝ 2 (gauge (K : Set (Ambient n))) x
  tangent : ∀ x ∈ frontier (K : Set (Ambient n)), ∀ v : Ambient n, v ≠ 0 →
    fderiv ℝ (gauge (K : Set (Ambient n))) x v = 0 →
      0 < fderiv ℝ (fderiv ℝ (gauge (K : Set (Ambient n)))) x v v
  holder : ∃ C ≥ (0 : ℝ), ∀ x ∈ frontier (K : Set (Ambient n)),
    ∀ y ∈ frontier (K : Set (Ambient n)),
      ‖fderiv ℝ (fderiv ℝ (gauge (K : Set (Ambient n)))) x -
        fderiv ℝ (fderiv ℝ (gauge (K : Set (Ambient n)))) y‖ ≤ C * ‖x - y‖ ^ α

private theorem smul_holder {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Directions n → ℝ} {w : Directions n → E} (hz : Holder α z) (hw : Holder α w) :
    Holder α (fun u => z u • w u) :=
  (hz.pair hw).map (fun p => p.1 • p.2) (fun _ => contDiffAt_fst.smul contDiffAt_snd)

theorem Bound.holder_on_level (hf : Bound α C f) (hα : 0 < α) (ha : α < 1)
    {s : Set (Ambient n)} (hs : IsCompact s) (hl : ∀ x ∈ s, f x = 1) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ s, ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ B * ‖x-y‖ ^ α := by
  have hn (z) (hz : z ∈ s) : z ≠ 0 := by
    rintro rfl
    have h₀ : f 0 = 0 := by simpa using hf.toRegular.hom 0 le_rfl 0
    exact zero_ne_one (h₀.symm.trans (hl _ hz))
  have hc : Holder α (fun u : Directions n => f u.val) :=
    Holder.of_c1 hα ha fun u => (hf.toRegular.at_dir u).of_le (by simp)
  have hd : Holder α (fun u : Directions n => fderiv ℝ (fderiv ℝ f) u.val) :=
    ⟨hf.toRegular.cont_second, _, hf.second⟩
  let q := fun u : Directions n => f u.val • fderiv ℝ (fderiv ℝ f) u.val
  have hq : Holder α q := smul_holder hc hd
  have he (z) (hz : z ∈ s) : fderiv ℝ (fderiv ℝ f) z =
      q ⟨_, Continuation.unit_mem (hn z hz)⟩ := by
    dsimp only [q, Continuation.unit]
    have hp := inv_pos.mpr (norm_pos_iff.mpr (hn z hz))
    rw [hf.toRegular.hom _ hp.le, hl _ hz, mul_one, hf.toRegular.fderiv₂_smul (hn z hz) hp,
      smul_inv_smul₀ hp.ne']
  obtain ⟨L,hL⟩ := compact_lip (F' := Continuation.unit) hs
    (fun z hz => (Continuation.unit_smooth (hn z hz)).of_le (by simp))
  obtain ⟨B,hB⟩ := hq.estimate
  refine ⟨B * (L:ℝ)^α, mul_nonneg hB.nonneg (Real.rpow_nonneg L.coe_nonneg _),
    fun x hx y hy => ?_⟩
  rw [he x hx, he y hy]
  have h := Real.rpow_le_rpow (norm_nonneg _) (hL.norm_sub_le hx hy) hα.le
  refine (hB.holder _ _).trans ((mul_le_mul_of_nonneg_left h hB.nonneg).trans_eq ?_)
  rw [Real.mul_rpow L.coe_nonneg (norm_nonneg _), mul_assoc]

theorem Admissible.gaugeBoundary (h : Admissible α K) (hα : 0 < α) (ha : α < 1) :
    GaugeBoundary α K := by
  obtain ⟨_,hf⟩ := h.2
  obtain ⟨hs, _, hi⟩ := (regular_positive_iff K).mp ⟨hf.toRegular, h.1⟩
  have hK := hs.zero_mem_interior hi
  obtain ⟨_, _,hg⟩ := (admissible_gauge_iff hα ha hK).mp h
  have hF : IsCompact (frontier (K : Set (Ambient n))) := K.isCompact.of_isClosed_subset
    isClosed_frontier (frontier_subset_closure.trans K.isClosed.closure_eq.le)
  have h₁ (x) (hx : x ∈ frontier (K : Set (Ambient n))) := h.gauge_frontier hα ha hK hx
  refine ⟨hs, hK, fun x hx => hg.toRegular.c2 x ?_, fun x hx => (h₁ x hx).2.2,
    hg.holder_on_level hα ha hF (fun x hx => (h₁ x hx).1)⟩
  rintro rfl
  simpa using (h₁ 0 hx).1

namespace GaugeBoundary

variable (h : GaugeBoundary α K)

include h

theorem gauge_pos (hx : x ≠ 0) : 0 < gauge (K : Set (Ambient n)) x := by
  rw [K.gauge_eq_innerSupportFun_polarBody h.inside]
  exact (innerSupportFun_pos_iff (K.zero_mem_interior_polarBody h.inside)).mpr hx

theorem level (hx : x ≠ 0) :
    (gauge (K : Set (Ambient n)) x)⁻¹ • x ∈ frontier (K : Set (Ambient n)) := by
  apply (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h.inside)).mp
  have hp := h.gauge_pos hx
  rw [gauge_smul_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul, inv_mul_cancel₀ hp.ne']

theorem regular : Regular (gauge (K : Set (Ambient n))) := by
  constructor
  · intro x
    rw [K.gauge_eq_innerSupportFun_polarBody h.inside, K.gauge_eq_innerSupportFun_polarBody h.inside,
      (Polar.symmetric h.inside h.symmetric).innerSupportFun_neg]
  · exact fun _ ha x => gauge_smul_of_nonneg ha x
  · intro x hx
    let a := gauge (K : Set (Ambient n)) x
    have hp : 0 < a := h.gauge_pos hx
    have hd := (h.c2 _ (h.level hx)).comp (f := fun z => a⁻¹ • z) x
      (contDiffAt_id.const_smul a⁻¹)
    apply (hd.const_smul a).congr_of_eventuallyEq
    refine Eventually.of_forall fun z => ?_
    dsimp only [Function.comp_apply]
    rw [gauge_smul_of_nonneg (inv_pos.mpr hp).le, smul_inv_smul₀ hp.ne']

theorem positive : Positive (gauge (K : Set (Ambient n))) := by
  let g := gauge (K : Set (Ambient n))
  have hg : Regular g := h.regular
  refine ⟨fun u => h.gauge_pos (dir_ne u), fun u v ho => ?_⟩
  have hp : 0 < g u.val := h.gauge_pos (dir_ne u)
  let a := fderiv ℝ g u.val v.val / g u.val
  let w := v.val - a • u.val
  have hw : w ≠ 0 := by
    intro he
    have hh := congrArg (fun z => ⟪z,v.val⟫) he
    simp only [w, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere v, ho, inner_zero_left, mul_zero, sub_zero, one_pow] at hh
    exact one_ne_zero hh
  have hz : fderiv ℝ g ((g u.val)⁻¹ • u.val) w = 0 := by
    rw [hg.fderiv_smul (dir_ne u) (inv_pos.mpr hp)]
    dsimp only [w,a]
    rw [map_sub, map_smul, smul_eq_mul, hg.euler (dir_ne u), div_mul_cancel₀ _ hp.ne', sub_self]
  have hh := h.tangent _ (h.level (dir_ne u)) w hw hz
  change 0 < fderiv ℝ (fderiv ℝ g) ((g u.val)⁻¹ • u.val) w w at hh
  rw [hg.fderiv₂_smul (dir_ne u) (inv_pos.mpr hp), inv_inv] at hh
  change 0 < g u.val * fderiv ℝ (fderiv ℝ g) u.val w w at hh
  have he := pos_of_mul_pos_right hh hp.le
  rw [← hg.gradient_derivative, shift hg (dir_ne u) v.val a, hg.gradient_derivative] at he
  exact he

theorem bound (hα : 0 < α) (ha : α < 1) :
    ∃ B, Bound α B (gauge (K : Set (Ambient n))) := by
  let g := gauge (K : Set (Ambient n))
  have hg : Regular g := h.regular
  have hp (u : Directions n) : 0 < g u.val := h.gauge_pos (dir_ne u)
  let ψ := fun z => (g z)⁻¹ • z
  have hc : ∀ u : Directions n, ContDiffAt ℝ 1 ψ u.val := fun u =>
    (((hg.at_dir u).of_le (by simp : (1 : ℕ∞ω) ≤ 2)).inv (hp u).ne').smul contDiffAt_id
  obtain ⟨L,hL⟩ := compact_lip (F' := ψ) (isCompact_sphere _ _) (fun z hz => hc ⟨z,hz⟩)
  let q := fun u : Directions n => fderiv ℝ (fderiv ℝ g) (ψ u.val)
  have he (u : Directions n) : q u = g u.val • fderiv ℝ (fderiv ℝ g) u.val := by
    dsimp only [q,ψ]
    rw [hg.fderiv₂_smul (dir_ne u) (inv_pos.mpr (hp u)), inv_inv]
  have hq : Continuous q := by
    rw [funext he]
    exact hg.cont_value.smul hg.cont_second
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := q) hq.continuousOn
  obtain ⟨C,hC,hC'⟩ := h.holder
  have hq' : Holder α q := by
    refine ⟨hq, max B (C * (L:ℝ)^α), fun u => (hB u (mem_univ _)).trans (le_max_left _ _),
      fun u v => ?_⟩
    have hr := Real.rpow_le_rpow (norm_nonneg _) (hL.norm_sub_le u.prop v.prop) hα.le
    refine (hC' _ (h.level (dir_ne u)) _ (h.level (dir_ne v))).trans
      ((mul_le_mul_of_nonneg_left hr hC).trans ?_)
    rw [Real.mul_rpow L.coe_nonneg (norm_nonneg _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hi : Holder α (fun u : Directions n => (g u.val)⁻¹) :=
    Holder.of_c1 (G := fun x => (g x)⁻¹) hα ha fun u =>
      ((hg.at_dir u).of_le (by simp)).inv (hp u).ne'
  apply bound_of_second hg
  refine (smul_holder hi hq').congr fun u => ?_
  rw [he, inv_smul_smul₀ (hp u).ne']

end GaugeBoundary

/-- The Hölder estimate and curvature inequality can both be tested on
the actual boundary using its defining function $g-1$. -/
theorem admissible_iff_gauge_boundary (hα : 0 < α) (ha : α < 1) :
    Admissible α K ↔ GaugeBoundary α K := by
  refine ⟨fun h => h.gaugeBoundary hα ha, fun h => ?_⟩
  exact (admissible_gauge_iff hα ha h.inside).mpr ⟨h.positive, h.bound hα ha⟩

end ChristoffelMinkowski.Zhang
