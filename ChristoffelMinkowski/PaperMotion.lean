module

public import ChristoffelMinkowski.FlowStatement
public import ChristoffelMinkowski.LabelFlowMotion

/-!
# The motion as a family of maps on the nonnegative time axis

The only unknown in (1.4) is the family of embeddings. We express
the curvature density in terms of its support function. At a fixed
label y the equation is evaluated at the unit supporting normal u.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

abbrev Time := ↥(Ici (0:ℝ))
abbrev Motion (n : ℕ) := Time → C(Directions n, Ambient n)

def time (t : ℝ) : Time := ⟨max t 0,le_max_right _ _⟩

@[simp] theorem time_val (t : Time) : time t.val = t :=
  Subtype.ext (max_eq_left t.prop)

theorem time_of_nonneg {t : ℝ} (ht : 0 ≤ t) : (time t).val = t := max_eq_left ht

variable {n k : ℕ} {φ : Directions n → ℝ} {Y : C(Directions n, Ambient n)}
  {X : Motion n} {W : ℝ → Slice n} {p : Directions n → ℝ}

/-- The unnormalized elementary symmetric function of the principal
radii, evaluated at the normal. -/
def density (k : ℕ) (Y : C(Directions n, Ambient n)) : Directions n → ℝ :=
  Newton.density k (extend (Embedding.support Y))

theorem density_eq (hi : Function.Injective Y) (hm : Immersed Y)
    (hp : Prescribed k (Embedding.support Y) p) : density k Y = p := by
  funext u
  obtain ⟨r,hr,he⟩ := hp u
  rw [density,← he]
  exact Newton.density_eq k (smooth_support hp hi hm) (by simpa only [extend_dir] using hr)

theorem density_principal (k : ℕ) (h : InitialHypersurface Y) :
    Prescribed k (Embedding.support Y) (density k Y) ∧ Continuous (density k Y) := by
  have hh := h.strictInitial
  choose r hr using hh.radii
  have hp : Prescribed k (Embedding.support Y) (fun u => pk k (r u)) :=
    fun u => ⟨_,hr u,rfl⟩
  obtain ⟨x,hx⟩ := Space.lift _ (smooth_support hp hh.injective hh.immersion)
  have he : ⇑(Space.P n k x) = density k Y := by
    funext u
    rw [Space.P_apply,hx,density]
  refine ⟨?_,by rw [← he]; exact ContinuousMap.continuous _⟩
  rwa [density_eq hh.injective hh.immersion hp]

/-- Joint smoothness up to the initial time. The smooth extension
has no equation at negative times. -/
def SmoothMotion (X : Motion n) : Prop :=
  ∃ Z : ℝ → Ambient n → Ambient n, ∀ (t : Time) (y : Directions n),
    Z t.val y.val = X t y ∧ ContDiffAt ℝ ∞ Z.uncurry (t.val,y.val)

/-- Equation (1.4) at time t. At zero the derivative is from the right. -/
def EquationAt (k : ℕ) (φ : Directions n → ℝ) (X : Motion n) (t : Time) : Prop :=
  ∀ (y u : Directions n), Embedding.Contact (X t) u y →
    HasDerivWithinAt (fun r : ℝ => X (time r) y)
      ((multiplier (area n) k (density k (X t)) φ * φ u ^ (-(1:ℝ)/k) -
        density k (X t) u ^ (-(1:ℝ)/k)) • u.val) (Ici 0) t.val

/-- Equation (1.4) on [0,∞). At t = 0 the derivative is from the right. -/
structure Flow (k : ℕ) (φ : Directions n → ℝ) (X : Motion n) : Prop where
  smooth : SmoothMotion X
  convex : ∀ t, InitialHypersurface (X t)
  equation : ∀ t, EquationAt k φ X t

/-- Restrict a solution in principal frames to nonnegative times. -/
def motion (W : ℝ → Slice n) : Motion n := fun t => (W t.val).X

theorem motion_convex {ψ : Ambient n → ℝ} {t : ℝ} (h : SolvesAt k ψ W t) :
    InitialHypersurface (W t).X := by
  apply StrictInitial.initialHypersurface
  exact ⟨h.injective,h.smooth,fun y => ⟨_,h.outward.supporting y⟩,
    fun u => by obtain ⟨r,hr,_⟩ := h.density u; exact ⟨r,hr⟩⟩

theorem motion_flow (hkn : k ≤ n) (hw : ∀ t, 0 ≤ t → SolvesAt k (radial φ) W t) :
    Flow k φ (motion W) := by
  refine ⟨⟨position W,fun t y => ⟨position_label _ _ _,(hw _ t.prop).spacetime.position y⟩⟩,
    fun t => motion_convex (hw _ t.prop),?_⟩
  intro t y u h
  have := directions_nonempty n
  have ht := hw t.val t.prop
  have he := ht.outward.unique u y h
  have hd := (ht.normal_motion hkn y).hasDerivWithinAt (s := Ici 0)
  rw [he] at hd
  have he' : (fun v : Directions n => radial φ v.val) = φ := funext (radial_val _)
  simp only [motion,density_eq ht.injective ht.smooth ht.density]
  rw [he',speed] at hd
  apply hd.congr _ _
  · intro r hr
    rw [time_of_nonneg hr]
  · rw [time_val]

end ChristoffelMinkowski.Paper
