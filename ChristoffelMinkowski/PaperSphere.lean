module

public import ChristoffelMinkowski.StrictTheorem
public import ChristoffelMinkowski.InitialHypersurface

/-!
# Data prescribed on the sphere

The great circles have unit speed. The value in the direction v
of the spherical Hessian plus the metric term is the second
derivative along the great circle plus the value at its initial point.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

variable {n k : ℕ} {φ : Directions n → ℝ} {X : C(Directions n, Ambient n)}

/-- Smoothness in local ambient extensions. -/
def Smooth (φ : Directions n → ℝ) : Prop :=
  ∀ u : Directions n, ∃ f : Ambient n → ℝ, ContDiffAt ℝ ∞ f u.val ∧
    ∀ᶠ y : Directions n in 𝓝 u, f y.val = φ y

/-- The extension is constant on rays. Only its values near the unit sphere matter. -/
def radial (φ : Directions n → ℝ) (x : Ambient n) := φ (directionOf x)

@[simp] theorem radial_val (φ : Directions n → ℝ) (u : Directions n) :
    radial φ u.val = φ u := by rw [radial,direction_unit]

theorem smooth_iff : Smooth φ ↔ ∀ u : Directions n, ContDiffAt ℝ ∞ (radial φ) u.val := by
  constructor
  · intro h u
    obtain ⟨f,hf,he⟩ := h u
    have hu := tube_sphere n u.prop
    have hd : Tendsto directionOf (𝓝 u.val) (𝓝 u) := by
      simpa only [direction_unit] using (directionOf_cont hu).tendsto
    have hg : ContDiffAt ℝ ∞ f (unit u.val) := by simpa [unit] using hf
    apply (hg.comp u.val (unit_smooth (tube_ne hu))).congr_of_eventuallyEq
    filter_upwards [hd.eventually he,(tube_open n).mem_nhds hu] with x hx hx'
    rw [Function.comp_apply,← directionOf_val hx']
    exact hx.symm
  · exact fun h u => ⟨radial φ,h u,Eventually.of_forall (radial_val _)⟩

def radius (h : Directions n → ℝ) (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :=
  deriv (deriv (fun t => h (circle u v ho t))) 0 + h u

theorem radius_eq {h : Directions n → ℝ} {u v : Directions n} {ho : ⟪u.val,v.val⟫ = 0}
    {r : ℝ} (hr : HasRadius u v ho h r) : radius h u v ho = r := by
  obtain ⟨d,hd,hd'⟩ := hr
  have he : deriv (fun t => h (circle u v ho t)) =ᶠ[𝓝 0] d :=
    hd.mono fun _ hx => hx.deriv
  rw [radius,he.deriv_eq,hd'.deriv,sub_add_cancel]

def root (k : ℕ) (φ : Directions n → ℝ) (u : Directions n) := φ u ^ (-(1:ℝ)/k)

theorem root_radius (k : ℕ) (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    HasRadius u v ho (root k φ) (radius (root k φ) u v ho) := by
  let f := fun x => radial φ x ^ (-(1:ℝ)/k)
  have hc : ContDiffAt ℝ ∞ f u.val := ((smooth_iff.mp hs) u).rpow_const_of_ne
    (by rw [radial_val]; exact (hp u).ne')
  have hh := WeakLimit.hasRadius_ambient u v ho hc
  have he : (fun y : Directions n => f y.val) = root k φ := by
    funext y
    simp only [f,radial_val,root]
  rw [he] at hh
  rw [radius_eq hh]
  exact hh

theorem strict_data (k : ℕ) (hs : Smooth φ) (hp : ∀ u, 0 < φ u)
    (hm : (∫ u : Directions n, φ u • u.val ∂area n) = 0)
    (hc : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0), 0 < radius (root k φ) u v ho) :
    WeakLimit.StrictData (area n) k (radial φ) := by
  refine ⟨smooth_iff.mp hs,by simpa only [radial_val] using hp,
    by simpa only [radial_val] using hm,fun u v ho => ?_⟩
  simp only [radial_val]
  exact ⟨_,hc u v ho,root_radius k hs hp _ _ _⟩

end ChristoffelMinkowski.Paper
