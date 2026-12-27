module

public import ChristoffelMinkowski.RadialSpeed
import Mathlib.Tactic.Linarith

/-!
# Derivatives of functions constant on rays

The second derivative at a unit vector has a mixed term involving the
first derivative. This term contributes to the drift in (6.2).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Newton

variable {n : ℕ} {u : Directions n} {v x : Ambient n} {r : ℝ} {g : Ambient n → ℝ}

structure OnRays (g : Ambient n → ℝ) : Prop where
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ g x
  scale : ∀ x, ∀ r : ℝ, 0 < r → g (r • x) = g x

namespace OnRays

variable (h : OnRays g)
include h

theorem radial (hx : x ≠ 0) : fderiv ℝ g x x = 0 :=
  Evolution.radial_eq_zero ((h.smooth x hx).differentiableAt (by simp)).hasFDerivAt (h.scale x)

theorem mixed (hx : x ≠ 0) (v : Ambient n) :
    fderiv ℝ (fderiv ℝ g) x v x = -fderiv ℝ g x v := by
  have hd := ((((h.smooth x hx).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_id x))
  have he : (fun y => fderiv ℝ g y y) =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_ne_nhds hx).mono fun _ hy => h.radial hy
  have hh := hd.unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq he)
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; simpa using DFunLike.congr_fun hh v)

theorem first (hx : x ≠ 0) (hr : 0 < r) :
    fderiv ℝ g (r • x) = r⁻¹ • fderiv ℝ g x := by
  have hd := ((h.smooth _ (smul_ne_zero hr.ne' hx)).differentiableAt (by simp)).hasFDerivAt.comp
    (f := fun z => r • z) x ((hasFDerivAt_id x).const_smul r)
  have he : g =ᶠ[𝓝 x] g ∘ fun z => r • z := Eventually.of_forall fun z => (h.scale z _ hr).symm
  ext w
  rw [← (hd.congr_of_eventuallyEq he).unique
    ((h.smooth x hx).differentiableAt (by simp)).hasFDerivAt]
  simp [hr.ne']

theorem second (hx : x ≠ 0) (hr : 0 < r) (v w : Ambient n) :
    fderiv ℝ (fderiv ℝ g) (r • x) v w = r⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ g) x v w := by
  have h₁ := (((h.smooth _ (smul_ne_zero hr.ne' hx)).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => r • z) x
      ((hasFDerivAt_id x).const_smul r)
  have h₂ := (((h.smooth x hx).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.const_smul r⁻¹
  have he : fderiv ℝ g ∘ (fun z => r • z) =ᶠ[𝓝 x] (fun z => r⁻¹ • fderiv ℝ g z) :=
    (eventually_ne_nhds hx).mono fun _ hy => h.first hy hr
  have hh := DFunLike.congr_fun (DFunLike.congr_fun (h₁.unique
    (h₂.congr_of_eventuallyEq he)) v) w
  simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,
    map_smul,smul_eq_mul] at hh
  rw [sq,mul_assoc,← hh,inv_mul_cancel_left₀ hr.ne']

theorem project_first (u : Directions n) (v : Ambient n) :
    fderiv ℝ g u.val (project u.val v) = fderiv ℝ g u.val v := by
  rw [project,map_sub,map_smul,h.radial (norm_ne_zero_iff.mp (by simp)),smul_zero,sub_zero]

theorem project_second (u : Directions n) (v : Ambient n) :
    fderiv ℝ (fderiv ℝ g) u.val v v =
      fderiv ℝ (fderiv ℝ g) u.val (project u.val v) (project u.val v) -
        2 * ⟪u.val,v⟫ * fderiv ℝ g u.val v := by
  have hx : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  simp only [project, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul,
    (h.smooth _ hx).isSymmSndFDerivAt (by simp) u.val v,h.mixed hx, h.radial hx]
  ring

theorem circle (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    ∃ d : ℝ → ℝ, d 0 = fderiv ℝ g u.val v.val ∧
      (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => g (Homotopy.circle u v ho s).val) (d r) r) ∧
      HasDerivAt d (fderiv ℝ (fderiv ℝ g) u.val v.val v.val) 0 := by
  let c (t : ℝ) := (Homotopy.circle u v ho t).val
  let w (t : ℝ) := -Real.sin t • u.val + Real.cos t • v.val
  have hc : c 0 = u.val := by simp [c,Homotopy.circle]
  have hw : w 0 = v.val := by simp [w]
  have dc (s) : HasDerivAt c (w s) s :=
    ((Real.hasDerivAt_cos s).smul_const u.val).add ((Real.hasDerivAt_sin s).smul_const v.val)
  have dw : HasDerivAt w (-u.val) 0 := by
    simpa [w] using! (((Real.hasDerivAt_sin 0).neg.smul_const u.val).add
      ((Real.hasDerivAt_cos 0).smul_const v.val))
  have hn (s) : c s ≠ 0 := norm_ne_zero_iff.mp (norm_eq_of_mem_sphere
    (Homotopy.circle u v ho s) ▸ (by simp : (1:ℝ) ≠ 0))
  refine ⟨fun s => fderiv ℝ g (c s) (w s),by dsimp only; rw [hc,hw],Eventually.of_forall
    (fun s => ((h.smooth _ (hn s)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (dc s)), ?_⟩
  have hd := ((((h.smooth _ (hn 0)).fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt 0 (dc 0)).clm_apply dw
  apply hd.congr_deriv
  simp [hc,hw,h.radial (show u.val ≠ 0 by rw [← hc]; exact hn 0)]

end OnRays

theorem Speed.onRays {k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t) :
    OnRays (Speed.U k W z t) :=
  ⟨fun _ hx => Speed.spatial hkn hw h hx, fun x _ hr => Speed.scale _ _ _ _ x hr⟩

end ChristoffelMinkowski.Continuation.Radial
