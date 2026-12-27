module

public import ChristoffelMinkowski.PaperMotion

/-!
# Recovering the principal frames of a smooth motion

A solution of (1.4) on the half-line determines all the entries of
the solution in principal frames. At time zero uniqueness of the
right derivative identifies the velocity of the smooth extension.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

variable {n k : ℕ} {φ : Directions n → ℝ} {Y : C(Directions n, Ambient n)}
  {X : Motion n} {W : ℝ → Slice n} {Z : ℝ → Ambient n → Ambient n}

theorem components (h : InitialHypersurface Y) :
    ∃ (ν : Directions n → Directions n) (κ : Directions n → Fin n → ℝ),
      Embedding.Outward Y ν ∧
        (∀ y, PrincipalRadii (Embedding.support Y) (ν y) (fun i => (κ y i)⁻¹)) ∧
        (∀ y, Monotone (κ y)) := by
  have hh := h.strictInitial
  choose ν hν using hh.supporting
  choose r hr using hh.radii
  let c := fun y i => (r (ν y) i)⁻¹
  refine ⟨ν,fun y => c y ∘ Tuple.sort (c y),
    ⟨hν,hh.width,fun y => immersed_tangent hh.immersion (hν y)⟩,
    fun y => ?_,fun _ => Tuple.monotone_sort _⟩
  simpa only [Function.comp_def,c,inv_inv] using (hr (ν y)).reorder (Tuple.sort (c y))

variable (hz : ∀ (t : Time) (y : Directions n),
    Z t.val y.val = X t y ∧ ContDiffAt ℝ ∞ Z.uncurry (t.val,y.val))

include hz in
theorem extension_at {t : ℝ} (ht : 0 ≤ t) (y : Directions n) :
    Z t y.val = X (time t) y ∧ ContDiffAt ℝ ∞ Z.uncurry (t,y.val) := by
  simpa only [time_of_nonneg ht] using hz (time t) y

include hz in
theorem EquationAt.velocity {t : Time} (h : EquationAt k φ X t) (y u : Directions n)
    (hu : Embedding.Contact (X t) u y) :
    Space.dt Z t.val y.val = speed (area n) k (density k (X t)) φ u • u.val := by
  have hd := Space.has_dt ((hz t y).2.differentiableAt (by simp))
  have hg : HasDerivWithinAt (fun r : ℝ => X (time r) y)
      (Space.dt Z t.val y.val) (Ici 0) t.val := by
    refine hd.hasDerivWithinAt.congr (fun r hr => (extension_at hz hr y).1.symm) ?_
    rw [time_val]
    exact (hz t y).1.symm
  exact (uniqueDiffOn_Ici 0 t.val t.prop).eq_deriv _ hg (h y u hu)

include hz in
theorem Flow.velocity (h : Flow k φ X) (t : Time) (y u : Directions n)
    (hu : Embedding.Contact (X t) u y) :
    Space.dt Z t.val y.val = speed (area n) k (density k (X t)) φ u • u.val :=
  (h.equation t).velocity hz y u hu

include hz in
/-- The lift needs convexity and the equation only at the times under
consideration. The position and its smooth extension are available at
the endpoints as well. -/
theorem lift_on (hkn : k ≤ n) (I : Set Time)
    (hc : ∀ t ∈ I, InitialHypersurface (X t))
    (hv : ∀ t ∈ I, ∀ (y u : Directions n), Embedding.Contact (X t) u y →
      Space.dt Z t.val y.val = speed (area n) k (density k (X t)) φ u • u.val) :
    ∃ W : ℝ → Slice n, motion W = X ∧ (∀ r, 0 ≤ r → SmoothMotionAt W r) ∧
      ∀ r, 0 ≤ r → time r ∈ I → SolvesAt k (radial φ) W r := by
  classical
  have := directions_nonempty n
  choose! ν κ hν hr ho using fun t ht => components (hc t ht)
  let p : Time → C(Directions n, ℝ) :=
    fun t => if ht : t ∈ I then ⟨density k (X t),(density_principal k (hc t ht)).2⟩ else 0
  let W : ℝ → Slice n := fun r => ⟨LabelFlow.restrictPosition (Z r),
    fun y => Space.dt Z r y.val,ν (time r),κ (time r),p (time r)⟩
  have he (r : ℝ) (hr : 0 ≤ r) : (W r).X = X (time r) := by
    ext y : 1
    have hs (u : Directions n) := (extension_at hz hr u).2
    exact ((LabelFlow.near_position hs).self_of_nhds y).trans (extension_at hz hr y).1
  have hs (r : ℝ) (hh : 0 ≤ r) : SmoothMotionAt W r := by
    have hd (u : Directions n) := (extension_at hz hh u).2
    exact ⟨Z,(LabelFlow.near_position hd).mono fun _ hv y => (hv y).symm,hd⟩
  refine ⟨W,funext fun t => (he _ t.prop).trans (congrArg X (time_val t)),hs,fun r hh ht => ?_⟩
  have hi := (hc (time r) ht).strictInitial
  have hd (u : Directions n) := (extension_at hz hh u).2
  have hp := (density_principal k (hc (time r) ht)).1
  have heq : ⇑(W r).p = density k (X (time r)) := by
    change ⇑(p (time r)) = _
    simp only [p,dite_eq_left ht]
    rfl
  refine ⟨LabelFlow.regular_position hd,?_,?_,?_,?_,ho _ ht,?_,?_,hs r hh⟩
  · rw [he _ hh]
    exact hν _ ht
  · rw [he _ hh]
    exact hr _ ht
  · rw [heq,he _ hh]
    exact hp
  · intro y
    have hv' := hv (time r) ht y _ ((hν _ ht).supporting y)
    rw [time_of_nonneg hh,Embedding.normal_velocity_eq hkn hp (hr _ ht y)] at hv'
    simp only [Continuation.velocity,W,p,dite_eq_left ht,radial_val]
    exact hv'
  · rw [he _ hh]
    exact hi.injective
  · rw [he _ hh]
    exact hi.immersion

/-- Every smooth flow in the original parametrization has a solution
in principal frames with exactly the same position. -/
theorem Flow.lift (h : Flow k φ X) (hkn : k ≤ n) :
    ∃ W : ℝ → Slice n, motion W = X ∧ ∀ t, 0 ≤ t → SolvesAt k (radial φ) W t := by
  obtain ⟨Z,hZ⟩ := h.smooth
  obtain ⟨W,he,_,hw⟩ := lift_on hZ (φ := φ) hkn univ
    (fun t _ => h.convex t) (fun t _ => h.velocity hZ t)
  exact ⟨W,he,fun r hh => hw r hh (mem_univ _)⟩

theorem flow_iff (hkn : k ≤ n) :
    Flow k φ X ↔ ∃ W : ℝ → Slice n,
      motion W = X ∧ ∀ t, 0 ≤ t → SolvesAt k (radial φ) W t := by
  refine ⟨fun h => h.lift hkn,?_⟩
  rintro ⟨W,rfl,hw⟩
  exact motion_flow hkn hw

end ChristoffelMinkowski.Paper

