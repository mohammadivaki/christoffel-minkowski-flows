module

public import ChristoffelMinkowski.FullInterval
public import ChristoffelMinkowski.FullIntervalSurface
public import ChristoffelMinkowski.FixedLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Additional estimate for the original labels

In the proof of Lemma 6.1 the spherical variable is the radial direction.
One may also ask for a single Hölder estimate on [0,T) × Sⁿ for the
original labels of the normal motion. We give that additional estimate
here. It uses the later result on convergence with fixed labels. The
radial proof of Lemmas 6.1 and 6.2 is independent of this argument.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.FullInterval

open Continuation Continuation.Radial

variable {n k : ℕ} {W V : ℝ → Slice n} {φ : Ambient n → ℝ} {a t T U α B C : ℝ}
  {z : Ambient n} {P : Continuation.Bounds} {I J : Set ℝ}

open LabelFlow

/-- Uniform convergence of the first derivative for large times and
smoothness on a compact initial interval give a global bound. -/
theorem derivative_bound (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) {Z : Ambient n → Ambient n}
    (hlim : TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ 1 (fun x => (W t).X (directionOf x) - centroid (body (W t))))
      (iteratedFDeriv ℝ 1 Z) atTop (sphere (0 : Ambient n) 1)) :
    ∃ B > 0, ∀ t, 0 ≤ t → ∀ u : Directions n, ‖fderiv ℝ (position W t) u.val‖ ≤ B := by
  let R (t : ℝ) (x : Ambient n) := position W t x - centroid (body (W t))
  have hl : ∀ᶠ t in atTop, ∀ u : Directions n,
      dist (iteratedFDeriv ℝ 1 Z u.val) (iteratedFDeriv ℝ 1 (R t) u.val) < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim 1 one_pos] with t ht u
    exact ht _ u.prop
  obtain ⟨S,hS⟩ := eventually_atTop.1 hl
  let A := max 1 S
  have ha : 0 < A := one_pos.trans_le (le_max_left _ _)
  have hc : ContinuousOn (Space.dx (position W)).uncurry
      (Icc 0 A ×ˢ sphere (0 : Ambient n) 1) := by
    intro p hp
    exact (Space.smooth_dx ((hw p.1 hp.1.1).spacetime.position
      ⟨p.2,hp.2⟩)).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_Icc.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn hc
  have hb (t) (ht : t ∈ Icc 0 A) (u : Directions n) :
      ‖fderiv ℝ (position W t) u.val‖ ≤ D := hD (t,u.val) ⟨ht,u.prop⟩
  refine ⟨max 1 (2+D),one_pos.trans_le (le_max_left _ _),fun t ht u => ?_⟩
  refine le_trans ?_ (le_max_right _ _)
  rcases le_total t A with h | h
  · exact (hb t ⟨ht,h⟩ u).trans (le_add_of_nonneg_left zero_le_two)
  have hd := (dist_triangle (iteratedFDeriv ℝ 1 (R t) u.val)
    (iteratedFDeriv ℝ 1 Z u.val) (iteratedFDeriv ℝ 1 (R A) u.val)).trans
    (add_le_add ((dist_comm _ _).trans_le (hS t ((le_max_right _ _).trans h) u).le)
      (hS A (le_max_right _ _) u).le)
  rw [dist_eq_norm] at hd
  have he (r : ℝ) : ‖iteratedFDeriv ℝ 1 (R r) u.val‖ = ‖fderiv ℝ (position W r) u.val‖ := by
    rw [norm_iteratedFDeriv_one]
    unfold R
    rw [fderiv_sub_const]
  rw [← he t]
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (by simpa only [one_add_one_eq_two] using hd)
      ((he A).trans_le (hb A ⟨ha.le,le_rfl⟩ u)))

/-- The translational part is removed independently at each time. -/
theorem position_lipschitz (g : Global k φ P W α C) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t)
    (hB : 0 < B) (hb : ∀ t, 0 ≤ t → ∀ u : Directions n, ‖fderiv ℝ (position W t) u.val‖ ≤ B) :
    ∃ L > 0, ∀ t, 0 ≤ t → ∀ x y, dist ((W t).X x) ((W t).X y) ≤ L * dist x y := by
  obtain ⟨D,hD⟩ := (compact_annulus n).exists_bound_of_continuousOn
    (f := fderiv ℝ unit) (fun _ hx =>
      ((unit_smooth (annulus_ne hx)).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  let L := max P.D (B * |D|)
  have hL : 0 < L := P.diameter_pos.trans_le (le_max_left _ _)
  refine ⟨4*L,mul_pos (by norm_num) hL,fun t ht x y => ?_⟩
  obtain ⟨z,hz⟩ := g.centers t ht
  have h t' (ht' : t' ∈ Ico t (t + P.duration)) :=
    regular_of_ball (hw t' (ht.trans ht'.1)) P.radius_pos (g.ball t ht z hz _ ht')
  have hr := (g.chart t ht z hz h).1
  have ht' : t ∈ Ico t (t + P.duration) := ⟨le_rfl,lt_add_of_pos_right _ P.duration_pos⟩
  have hX (u) : ‖(W t).X u - z‖ ≤ P.D := by
    obtain ⟨v,rfl⟩ := (graph h).onto t ht' u
    rw [(graph h).radial t ht' v,add_sub_cancel_left,
      norm_smul_of_nonneg ((graph h).positive t ht' v).le,norm_eq_of_mem_sphere,mul_one]
    exact (hr t ht' v).2
  let f := fun w : Ambient n => position W t (unit w) - z
  have hd (w) (hw' : w ∈ annulus n) : DifferentiableAt ℝ (position W t) (unit w) :=
    (((hw t ht).spacetime.position ⟨_,unit_mem (annulus_ne hw')⟩).comp
      (f := fun x => (t,x)) (unit w) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
        (by simp)
  have hs (w) (hw' : w ∈ annulus n) : DifferentiableAt ℝ f w :=
    ((hd w hw').comp _ ((unit_smooth (annulus_ne hw')).differentiableAt (by simp))).sub_const _
  have hf (w) (_ : w ∈ annulus n) : ‖f w‖ ≤ L :=
    (hX _).trans (le_max_left _ _)
  have hf' (w) (hw' : w ∈ annulus n) : ‖fderiv ℝ f w‖ ≤ L := by
    rw [show f = (fun q => (position W t ∘ unit) q - z) from rfl, fderiv_sub_const,
      fderiv_comp _ (hd w hw') ((unit_smooth (annulus_ne hw')).differentiableAt (by simp))]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hb t ht ⟨_,unit_mem (annulus_ne hw')⟩)
        ((hD w hw').trans (le_abs_self D)) (norm_nonneg _) hB.le).trans (le_max_right _ _))
  have hh := Short.belt_lip hL.le hs hf hf' x y
  have he (u : Directions n) : f u.val = (W t).X u - z := by simp [f,position_label,unit]
  rw [he x,he y,dist_sub_right] at hh
  exact hh


/-- Transfer to the original labels, retaining constants independent
of the endpoint. -/
theorem Global.material (g : Global k φ P W α C) (hα : 0 < α) (hC : 0 < C)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) {Z : Ambient n → Ambient n}
    (hlim : TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ 1 (fun x => (W t).X (directionOf x) - centroid (body (W t))))
      (iteratedFDeriv ℝ 1 Z) atTop (sphere (0 : Ambient n) 1)) :
    ∃ A > 0, ∀ T > 0, ∀ V : ℝ → Slice n, (V 0).X = (W 0).X → SolvesOn k φ V 0 T →
      (∀ t ∈ Ico 0 T, ∀ y, |speedF k V t y| ≤ A ∧ |net k φ V t y| ≤ A) ∧
      Parabolic (Ico 0 T) α A (speedF k V) ∧ Parabolic (Ico 0 T) α A (net k φ V) := by
  obtain ⟨B,hB,hb⟩ := derivative_bound hw hlim
  obtain ⟨L,hL,hℓ⟩ := position_lipschitz g hw hB hb
  have ha : C ≤ labelConstant P α C L :=
    (le_add_of_nonneg_right hC.le).trans (le_max_left _ _)
  refine ⟨_,hC.trans_le ha,fun T hT V h₀ hv => ?_⟩
  have he := flow_uniqueness hk hkn hd 0 T hT V W h₀ hv (fun t ht => hw t ht.1)
  have f := g.restrict hw hv he
  have hs : ∀ t ∈ Ico 0 T, ∀ x y, dist ((V t).X x) ((V t).X y) ≤ L * dist x y := by
    intro t ht x y
    rw [he ht]
    exact hℓ t ht.1 x y
  have ht (t : ℝ) (h : t ∈ Ico 0 T) (s : ℝ) (h' : s ∈ Ico 0 T) (y : Directions n) :=
    f.time_chord hv h h' y
  obtain ⟨h₁,h₂⟩ := f.on_graphs
  exact ⟨fun _ h y => ⟨(h₁.bounded h y).trans ha,(h₂.bounded h y).trans ha⟩,
    h₁.labels hα hC ht hL.le hs,h₂.labels hα hC ht hL.le hs⟩

end ChristoffelMinkowski.Spherical.FullInterval

namespace ChristoffelMinkowski.Spherical

open Continuation FullInterval

/-- A fixed-label version of Lemma 6.1, as a consequence of the
convergence of the parametrized hypersurfaces. -/
theorem lemma_6_1_fixed_labels {n k : ℕ} {φ : Ambient n → ℝ} {X : C(Directions n, Ambient n)}
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ) (hx : StrictInitial X) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∃ A > 0, ∀ T > 0, ∀ W : ℝ → Slice n,
      (W 0).X = X → SolvesOn k φ W 0 T →
      (∀ t ∈ Ico 0 T, ∀ y, |speedF k W t y| ≤ A ∧ |net k φ W t y| ≤ A) ∧
      Parabolic (Ico 0 T) α A (speedF k W) ∧ Parabolic (Ico 0 T) α A (net k φ W) := by
  obtain ⟨W,h₀,hw,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ht⟩ :=
    theorem_1_1_fixed_labels hk hkn hd hx
  obtain ⟨P,α,hα,C,hC,h⟩ := FullInterval.global hk hkn hd hw
  obtain ⟨A,hA,hf⟩ := h.material hα.1 hC hk hkn hd hw (ht 1)
  exact ⟨α,hα,A,hA,fun T hT V hv => hf T hT V (hv.trans h₀.symm)⟩

end ChristoffelMinkowski.Spherical

