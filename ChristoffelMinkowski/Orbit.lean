module

public import ChristoffelMinkowski.SmoothFlow
public import ChristoffelMinkowski.CentroidLimit
public import ChristoffelMinkowski.LocalFlow
public import ChristoffelMinkowski.RadiusContinuity
import Mathlib.Tactic.IntervalCases

/-!
# Compactness of the translated hypersurfaces in Section 6

The norm on the support functions is bounded by the maximum of
their first three uniform norms, of orders zero, one and two. We take
the closure in this norm only after the estimates on the actual orbit.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Approximation Continuation
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n}

/-- Homogeneous extension of degree one. -/
def extend (s : C(Directions n, ℝ)) (w : Ambient n) : ℝ :=
  if hw : w = 0 then 0 else
    ‖w‖ * s ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩

@[simp] theorem extend_dir (s : C(Directions n, ℝ)) (u : Directions n) :
    extend s u.val = s u := by
  have hn := norm_eq_of_mem_sphere u
  have hu : u.val ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  rw [extend, dite_eq_right hu]
  simp [hn]

theorem extend_eval (w : Ambient n) :
    ∃ (a : ℝ) (u : Directions n), ∀ s : C(Directions n, ℝ), extend s w = a * s u := by
  by_cases hw : w = 0
  · obtain ⟨u⟩ := directions_nonempty n
    exact ⟨0, u, fun s => by simp [extend, hw]⟩
  · exact ⟨‖w‖, ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw]⟩, fun s => dite_eq_right hw⟩

/-- The properties of the space of smooth functions used in the compactness argument. The map P is the area
density and L represents the restrictions of linear functions. -/
structure SupportSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n k : ℕ) where
  S : E →L[ℝ] C(Directions n, ℝ)
  L : Ambient n →ₗ[ℝ] E
  restrict : ∀ c, S (L c) = linear n c
  injective : Function.Injective S
  norm_bound : ∀ y w : E, ∀ δ : ℝ, 0 < δ →
    (∀ m : ℕ, m ≤ 2 → ∀ u : Directions n,
      dist (iteratedFDeriv ℝ m (extend (S y)) u.val)
           (iteratedFDeriv ℝ m (extend (S w)) u.val) ≤ δ) → dist y w ≤ δ
  P : E → C(Directions n, ℝ)
  continuous : Continuous P
  invariant : ∀ y c, P (y + L c) = P y
  homogeneous : ∀ y (a : ℝ), 0 < a → P (a • y) = a ^ k • P y
  prescribed : ∀ y p, Prescribed k (S y) p → ⇑(P y) = p
  lift : ∀ s : C(Directions n, ℝ), (∀ u : Directions n, ContDiffAt ℝ ∞ (extend s) u.val) →
    ∃ y, S y = s
  newton : ∀ y, (∃ p, Prescribed k (S y) p) →
    (∃ c : Ambient n, ∀ u : Directions n, 0 < S y u - ⟪c, u.val⟫) →
    ∃ D, HasFDerivAt P D y ∧ Nonempty (NewtonTensor S D)

namespace SupportSpace
variable (A : SupportSpace E n k)

theorem invariant_of_linear (y w : E) (h : A.S y - A.S w ∈ (linear n).range) :
    A.P y = A.P w := by
  obtain ⟨c, hc⟩ := h
  have he : y = w + A.L c := by
    apply A.injective
    rw [map_add, A.restrict, hc, add_sub_cancel]
  rw [he, A.invariant]

def J (y : E) := body (A.S y)

def center (y : E) : E := y + A.L (-centroid (A.J y))

theorem center_apply (y : E) (u : Directions n) :
    A.S (A.center y) u = A.S y u - ⟪centroid (A.J y), u.val⟫ := by
  rw [center, map_add, A.restrict]
  change A.S y u + ⟪-centroid (A.J y), u.val⟫ = _
  rw [inner_neg_left, sub_eq_add_neg]

theorem centered (y : E) :
    A.J (A.center y) = (fun v => v - centroid (A.J y)) '' A.J y :=
  body_translate (A.center_apply y)

theorem extend_continuous (w : Ambient n) : Continuous (fun y => extend (A.S y) w) := by
  obtain ⟨a, u, hu⟩ := extend_eval w
  simp_rw [hu]
  exact continuous_const.mul ((ContinuousMap.evalCLM ℝ u).continuous.comp A.S.continuous)

theorem cauchy {x : ℕ → E} {g : Ambient n → ℝ}
    (ht : WeakLimit.SmoothLimit (fun j => extend (A.S (x j))) g) : CauchySeq x := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have h (m : ℕ) := Metric.tendstoUniformlyOn_iff.mp (ht m) (ε / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h 0).and ((h 1).and (h 2)))
  refine ⟨N, fun i hi j hj => lt_of_le_of_lt (A.norm_bound _ _ (ε / 2) (by positivity) ?_)
    (half_lt_self hε)⟩
  intro m hm u
  have hd (p : ℕ) (hp : N ≤ p) :
      dist (iteratedFDeriv ℝ m g u.val) (iteratedFDeriv ℝ m (extend (A.S (x p))) u.val) < ε / 4 := by
    interval_cases m
    · exact (hN p hp).1 _ u.prop
    · exact (hN p hp).2.1 _ u.prop
    · exact (hN p hp).2.2 _ u.prop
  exact (dist_triangle_left _ _ (iteratedFDeriv ℝ m g u.val)).trans
    (by linarith [hd i hi, hd j hj])

end SupportSpace
end ChristoffelMinkowski.Spherical

namespace ChristoffelMinkowski.Spherical

/-- The smooth case of Alexandrov–Fenchel–Jessen used after (6.6). -/
def AFJ (n k : ℕ) : Prop :=
  ∀ B D : WeakLimit.Support (Ambient n) n, B.Strict → D.Strict →
    (∀ u, pk k (B.radii u) = pk k (D.radii u)) →
    ∃ c : Ambient n, ∀ u : Directions n, D.s u.val = B.s u.val + ⟪c, u.val⟫

namespace SupportSpace
variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : SupportSpace E n k) {K U : Set (Ambient n)} {M : ℕ → ℝ} {Y : Set E}

/-- Bounds on an open neighborhood imply the same bounds on a smaller
neighborhood for every limit of supports. -/
theorem closure_bounds (hu : IsOpen U) (hc : IsCompact K) (hku : K ⊆ U)
    (hd : ∀ y ∈ Y, ContDiffOn ℝ ∞ (extend (A.S y)) U)
    (hb : ∀ m y, y ∈ Y → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (extend (A.S y)) w‖ ≤ M m)
    (y : E) (hy : y ∈ closure Y) :
    ContDiffOn ℝ ∞ (extend (A.S y)) (interior K) ∧
    ∀ m, ∀ w ∈ interior K, ‖iteratedFDeriv ℝ m (extend (A.S y)) w‖ ≤ M m := by
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hy
  obtain ⟨σ, g, hσ, hg, hlim⟩ := Compactness.smooth_subseq
    (f := fun i => extend (A.S (x i))) hu hc hku
    (fun i => hd _ (hx i)) (fun m i => hb m _ (hx i))
  have he : EqOn (extend (A.S y)) g (interior K) := by
    intro w hw
    have H := (hlim 0).tendsto_at hw
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
    have hxg : Tendsto (fun j => extend (A.S (x (σ j))) w) atTop (𝓝 (g w)) := by
      simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
        ((continuousMultilinearCurryFin0 ℝ (Ambient n) ℝ).continuous.tendsto _).comp H
    exact tendsto_nhds_unique
      ((A.extend_continuous w).continuousAt.tendsto.comp (ht.comp hσ.tendsto_atTop)) hxg
  refine ⟨hg.congr he, fun m w hw => ?_⟩
  have he' : extend (A.S y) =ᶠ[𝓝 w] g :=
    eventually_of_mem (isOpen_interior.mem_nhds hw) fun _ hx => he hx
  rw [(he'.iteratedFDeriv ℝ m).self_of_nhds]
  exact le_of_tendsto ((hlim m).tendsto_at hw).norm
    (Eventually.of_forall fun j => hb m _ (hx (σ j)) w (hku (interior_subset hw)))

/-- Limits of the smooth, uniformly bounded families are represented in
the same space. Completeness in the norm of order two is unnecessary. -/
theorem compact_of_bounds (hu : IsOpen U)
    (hs : sphere (0 : Ambient n) 1 ⊆ U)
    (hd : ∀ y ∈ Y, ContDiffOn ℝ ∞ (extend (A.S y)) U)
    (hb : ∀ m y, y ∈ Y → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (extend (A.S y)) w‖ ≤ M m) :
    IsCompact (closure Y) := by
  obtain ⟨K, hc, hsk, hku⟩ := exists_compact_between (isCompact_sphere _ _) hu hs
  have h := A.closure_bounds hu hc hku hd hb
  obtain ⟨L, hL, hsl, hlk⟩ := exists_compact_between (isCompact_sphere _ _) isOpen_interior hsk
  apply isCompact_iff_isSeqCompact.mpr
  intro x hx
  obtain ⟨σ, g, hσ, hg, ht⟩ := Compactness.smooth_subseq
    (f := fun j => extend (A.S (x j))) isOpen_interior hL hlk
    (fun i => (h _ (hx i)).1) (fun m i => (h _ (hx i)).2 m)
  let s : C(Directions n, ℝ) :=
    ⟨fun u => g u.val, continuous_iff_continuousAt.mpr fun u =>
      (hg.contDiffAt (isOpen_interior.mem_nhds (hsl u.prop))).continuousAt.comp
        (f := Subtype.val) continuous_subtypeVal.continuousAt⟩
  have hpt (w : Ambient n) (hw : w ∈ interior L) :
      Tendsto (fun j => extend (A.S (x (σ j))) w) atTop (𝓝 (g w)) := by
    have H := (ht 0).tendsto_at hw
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ (Ambient n) ℝ).continuous.tendsto _).comp H
  have he (w : Ambient n) (hw : w ∈ interior L) : extend s w = g w := by
    obtain ⟨a, u, ha⟩ := extend_eval w
    have h₁ : Tendsto (fun j => A.S (x (σ j)) u) atTop (𝓝 (s u)) := by
      simpa only [extend_dir] using! hpt u.val (hsl u.prop)
    have h₂ := hpt w hw
    simp_rw [ha] at h₂
    exact (ha s).trans (tendsto_nhds_unique (h₁.const_mul a) h₂)
  have heq (u : Directions n) : extend s =ᶠ[𝓝 u.val] g :=
    eventually_of_mem (isOpen_interior.mem_nhds (hsl u.prop)) he
  obtain ⟨y, hy⟩ := A.lift s fun u =>
    (hg.contDiffAt (isOpen_interior.mem_nhds (hsl u.prop))).congr_of_eventuallyEq (heq u)
  have hlim : Tendsto (x ∘ σ) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu (m : ℕ) := Metric.tendstoUniformlyOn_iff.mp (ht m) (ε / 2) (half_pos hε)
    filter_upwards [hu 0, hu 1, hu 2] with j h₀ h₁ h₂
    rw [dist_comm]
    refine lt_of_le_of_lt (A.norm_bound _ _ (ε / 2) (half_pos hε) ?_) (half_lt_self hε)
    intro m hm u
    rw [hy, ((heq u).iteratedFDeriv ℝ m).self_of_nhds]
    interval_cases m
    · exact (h₀ _ (hsl u.prop)).le
    · exact (h₁ _ (hsl u.prop)).le
    · exact (h₂ _ (hsl u.prop)).le
  exact ⟨y, isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun j => hx (σ j)),
    σ, hσ, hlim⟩
end SupportSpace
end ChristoffelMinkowski.Spherical
