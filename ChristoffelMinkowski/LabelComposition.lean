module

public import ChristoffelMinkowski.LabelCompositionCalculus
public import ChristoffelMinkowski.MotionExtension
public import ChristoffelMinkowski.SmoothLabels

/-!
# Smooth convergence in the original labels

The embedding translated by its centroid is the inverse Gauss map
composed with the normal map at the same time. We pass to the limit in
this identity at every order of differentiation. A fixed dilation is
allowed for the normalization in (6.6).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {B : ℝ → WeakLimit.Support (Ambient n) n} {D : WeakLimit.Support (Ambient n) n}
    {ν : Directions n ≃ₜ Directions n}

theorem SmoothOnSphere.radial {f : Directions n → Directions n} (h : SmoothOnSphere f)
    (x : Ambient n) (hx : x ∈ sphere (0 : Ambient n) 1) :
    ContDiffAt ℝ ∞ (fun w => (f (directionOf w)).val) x := by
  have ht := tube_sphere n hx
  obtain ⟨Z,hZ,he⟩ := h (directionOf x)
  rw [directionOf_val ht] at hZ
  apply (hZ.comp x (unit_smooth (tube_ne ht))).congr_of_eventuallyEq
  filter_upwards [(directionOf_cont ht).eventually he,
    (tube_open _).mem_nhds ht] with y hy hy'
  rw [Function.comp_apply,← directionOf_val hy']
  exact hy.symm

theorem label_composition_scaled {a : ℝ} (hν : SmoothOnSphere ν)
    (hb : ∀ t, 0 ≤ t → (B t).Strict ∧
      ∃ η : Directions n ≃ₜ Directions n, (∀ y, η y = (W t).ν y) ∧
        SmoothOnSphere η ∧ SmoothOnSphere η.symm ∧
        ∀ u, (B t).embedding u =
          a • ((W t).X (η.symm u) - centroid (body (W t))))
    (hg : ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (B t).gauss)
      (iteratedFDeriv ℝ m D.gauss) atTop (sphere (0 : Ambient n) 1))
    (hn : ∀ m : ℕ, TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ m (fun x => ((W t).ν (directionOf x)).val))
      (iteratedFDeriv ℝ m (fun x => (ν (directionOf x)).val)) atTop
      (sphere (0 : Ambient n) 1)) :
    ∀ m : ℕ, TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ m (fun x =>
        a • ((W t).X (directionOf x) - centroid (body (W t)))))
      (iteratedFDeriv ℝ m (fun x => D.gauss (ν (directionOf x)).val)) atTop
      (sphere (0 : Ambient n) 1) := by
  let f := fun t x => ((W t).ν (directionOf x)).val
  have hc : ∀ᶠ t in atTop, ∀ x ∈ sphere (0 : Ambient n) 1,
      ContDiffAt ℝ ∞ (f t) x ∧ f t x ∈ sphere (0 : Ambient n) 1 ∧
        ContDiffAt ℝ ∞ (B t).gauss (f t x) := by
    filter_upwards [eventually_ge_atTop 0] with t ht x hx
    obtain ⟨_,η,he,hη,_⟩ := hb t ht
    refine ⟨?_,((W t).ν (directionOf x)).prop,(B t).gauss_smooth _⟩
    simpa only [he,f] using hη.radial x hx
  intro m
  have h := Composition.uniform_comp (f := f) (g := fun t => (B t).gauss)
    (isCompact_sphere _ _) hν.radial (fun y hy => D.gauss_smooth ⟨y,hy⟩)
    (fun x _ => (ν (directionOf x)).prop) hc hn hg m
  apply h.congr
  filter_upwards [eventually_ge_atTop 0] with t ht
  obtain ⟨_,η,he,_,_,hp⟩ := hb t ht
  have heq : (B t).gauss ∘ f t =
      fun x => a • ((W t).X (directionOf x) - centroid (body (W t))) := by
    funext x
    change (B t).embedding ((W t).ν (directionOf x)) = _
    rw [← he,hp,η.symm_apply_apply]
  rw [heq]
  exact fun _ _ => rfl

/-- The convergence assertion of Theorem 1.1 at fixed labels. -/
theorem label_composition (_hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hν : SmoothOnSphere ν)
    (_hs : D.Strict)
    (hb : ∀ t, 0 ≤ t → (B t).Strict ∧
      ∃ η : Directions n ≃ₜ Directions n, (∀ y, η y = (W t).ν y) ∧
        SmoothOnSphere η ∧ SmoothOnSphere η.symm ∧
        ∀ u, (B t).embedding u = (W t).X (η.symm u) - centroid (body (W t)))
    (hg : ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (B t).gauss)
      (iteratedFDeriv ℝ m D.gauss) atTop (sphere (0 : Ambient n) 1))
    (hn : ∀ m : ℕ, TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ m (fun x => ((W t).ν (directionOf x)).val))
      (iteratedFDeriv ℝ m (fun x => (ν (directionOf x)).val)) atTop
      (sphere (0 : Ambient n) 1)) :
    ∀ m : ℕ, TendstoUniformlyOn
      (fun t => iteratedFDeriv ℝ m (fun x =>
        (W t).X (directionOf x) - centroid (body (W t))))
      (iteratedFDeriv ℝ m (fun x => D.gauss (ν (directionOf x)).val)) atTop
      (sphere (0 : Ambient n) 1) := by
  -- The composition itself only uses the two smooth limits and the change of labels.
  simpa only [one_smul] using label_composition_scaled (a := 1) hν
    (by simpa only [one_smul] using hb) hg hn

end ChristoffelMinkowski.Spherical
