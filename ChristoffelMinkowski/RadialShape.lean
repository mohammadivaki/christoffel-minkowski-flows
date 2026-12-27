module

public import ChristoffelMinkowski.RadialChange
public import ChristoffelMinkowski.NewtonField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The shape operator of a radial graph

The outward normal is a smooth function of the radial direction,
the radius and its first derivative. Differentiate this expression after
radial projection from a point on the hypersurface. In the principal
directions of the inverse Gauss map the resulting endomorphism acts
by the reciprocals of the principal radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Newton RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {P : Bounds} {u v : Directions n}

abbrev SecondJet (n : ℕ) := FirstJet n × (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)

def dataAt (f : Ambient n → ℝ) (u : Directions n) : SecondJet n :=
  ((u.val, f u.val, fderiv ℝ f u.val), fderiv ℝ (fderiv ℝ f) u.val)

namespace Shape

def normal (j : FirstJet n) := unit (normalVector j)

def argument (f : Ambient n → ℝ) (x : Ambient n) : FirstJet n :=
  (unit x, f (unit x), fderiv ℝ f (unit x))

theorem normal_smooth {j : FirstJet n} (hu : j.1 ∈ sphere (0 : Ambient n) 1)
    (hr : 0 < j.2.1) : ContDiffAt ℝ ∞ normal j :=
  (unit_smooth (normalVector_ne hu hr)).comp j normalVector_smooth.contDiffAt

/-- Differentiate the normal after projecting the point onto its unit ray. -/
def response (j : SecondJet n) : Ambient n →L[ℝ] Ambient n :=
  let D := fderiv ℝ unit (j.1.2.1 • j.1.1)
  (fderiv ℝ normal j.1).comp
    (D.prod ((j.1.2.2.comp D).prod (j.2.comp D)))

def operator (j : SecondJet n) (w : Ambient n) : Ambient n :=
  response j (project (normal j.1) w)

theorem normal_at (h : Regular W z t) (u : Directions n)
    (hb : ∀ u : Directions n, radius W z t u.val ∈ Icc (2 * P.δ) P.D) :
    normal (dataAt (radius W z t) u).1 = ((W t).ν (label W z t u)).val := by
  have bound (m : ℕ) : ∃ C : ℝ, ∀ u : Directions n,
      ‖iteratedFDeriv ℝ m (radius W z t) u.val‖ ≤ C := by
    have hc : ContinuousOn (iteratedFDeriv ℝ m (radius W z t)) (sphere (0 : Ambient n) 1) :=
      fun x hx => ((h.spatial ⟨x,hx⟩).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C,hC⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hc
    exact ⟨C, fun u => hC _ u.prop⟩
  choose B hB using bound
  let R : RadialSlice (W t) P B := ⟨z, radius W z t, label W z t, h.onto, h.radial,
    h.spatial, hb, hB, interior_subset h.inside⟩
  have he := R.normal_formula u h.normal
  rw [radialNormal, norm_eq_of_mem_sphere, one_smul, show unit u.val = u.val by simp [unit]] at he
  exact he

private theorem unit_smul {r : ℝ} (hr : 0 < r) (u : Directions n) :
    unit (r • u.val) = u.val := by
  rw [unit, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos hr,
    inv_smul_smul₀ hr.ne']

private theorem along_normal {f : Ambient n → ℝ}
    (hs : ContDiffAt ℝ ∞ f u.val) (hr : 0 < f u.val)
    {Y : ℝ → Ambient n} {a : Ambient n} (hy : Y 0 = f u.val • u.val) (hd : HasDerivAt Y a 0) :
    HasDerivAt (fun s => normal (argument f (Y s))) (response (dataAt f u) a) 0 := by
  have hn : f u.val • u.val ≠ 0 := smul_ne_zero hr.ne' (tube_ne (tube_sphere n u.prop))
  have hu : HasFDerivAt unit (fderiv ℝ unit (f u.val • u.val)) (Y 0) := by
    rw [hy]
    exact ((unit_smooth hn).differentiableAt (by simp)).hasFDerivAt
  have h₁ : HasFDerivAt f (fderiv ℝ f u.val) (unit (Y 0)) := by
    rw [hy, unit_smul hr]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) u.val) (unit (Y 0)) := by
    rw [hy, unit_smul hr]
    exact ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h₃ : HasFDerivAt normal (fderiv ℝ normal (dataAt f u).1) (argument f (Y 0)) := by
    rw [argument, hy, unit_smul hr]
    exact ((normal_smooth (j := (dataAt f u).1) u.prop hr).differentiableAt
      (by simp)).hasFDerivAt
  have h := hu.comp_hasDerivAt 0 hd
  have hh := HasDerivAt.prodMk h (HasDerivAt.prodMk (h₁.comp_hasDerivAt 0 h)
    (h₂.comp_hasDerivAt 0 h))
  have hd' := h₃.comp_hasDerivAt (f := fun s => argument f (Y s)) 0 hh
  exact hd'

theorem eigen {B : WeakLimit.Support (Ambient n) n} {f : Ambient n → ℝ}
    (hs : ContDiffAt ℝ ∞ f u.val) (hr : 0 < f u.val) (hp : B.Strict)
    (he : B.gauss v.val = f u.val • u.val)
    (hi : ∀ w : Directions n, normal (argument f (B.gauss w.val)) = w.val)
    (i : Fin n) : response (dataAt f u) (Newton.direction B v i) =
      (B.radii v i)⁻¹ • Newton.direction B v i := by
  let a := Newton.direction B v i
  have hv : HasDerivAt (fun s => (curve v a s).val) a 0 := by
    simpa only [tangent, show ⟪v.val,a⟫ = 0 from perpendicular B v i,
      zero_smul, sub_zero] using curve_deriv v a
  let Y := fun s => B.gauss (curve v a s).val
  have hy : Y 0 = f u.val • u.val := by simpa [Y] using he
  have hd : HasDerivAt Y (B.radii v i • a) 0 := by
    have h₀ : HasFDerivAt B.gauss (fderiv ℝ B.gauss v.val) (curve v a 0).val := by
      rw [curve_zero]
      exact ((B.gauss_smooth v).differentiableAt (by simp)).hasFDerivAt
    exact (h₀.comp_hasDerivAt 0 hv).congr_deriv (congrArg Subtype.val (B.dGauss_eigen v i))
  have h := along_normal hs hr hy hd
  have hh : (fun s => normal (argument f (Y s))) = fun s => (curve v a s).val :=
    funext fun _ => hi _
  rw [hh, map_smul] at h
  exact (inv_smul_eq_iff₀ (hp v i).ne').mpr (h.unique hv).symm |>.symm

theorem components {B : WeakLimit.Support (Ambient n) n} {j : SecondJet n}
    (hv : normal j.1 = v.val)
    (he : ∀ i, response j (Newton.direction B v i) = (B.radii v i)⁻¹ • Newton.direction B v i) :
    Components v.val (Newton.direction B v) (operator j) (diag (fun i => (B.radii v i)⁻¹)) := by
  have ha := Frame.of_basis B v
  have hh (w) : operator j w =
      ∑ i, ⟪Newton.direction B v i,w⟫ • ((B.radii v i)⁻¹ • Newton.direction B v i) := by
    rw [operator, hv, ← ha.expansion]
    simp only [map_sum, map_smul, he]
  constructor
  · intro w
    simp [hh, inner_sum, real_inner_smul_right, ha.normal]
  · intro w i
    simp [hh, inner_sum, real_inner_smul_right, ha.orth, diag, ite_mul, mul_comm]

/-- Newton transformations of the shape operator in the ambient space. -/
def transformation (j : SecondJet n) : ℕ → Ambient n → Ambient n
  | 0, w => project (normal j.1) w
  | l + 1, w =>
    let Y := fun v => transformation j l (operator j v)
    ambientScalar l Y • project (normal j.1) w - Y w

def symmetric (j : SecondJet n) : ℕ → ℝ
  | 0 => 1
  | l + 1 => ambientScalar l (fun w => transformation j l (operator j w))

theorem transformation_components {j : SecondJet n} {a : Fin n → Ambient n}
    {M : Mat n} (ha : Frame (normal j.1) a)
    (hc : Components (normal j.1) a (operator j) M) (l : ℕ) :
    Components (normal j.1) a (transformation j l) (tensor l M) := by
  induction l with
  | zero =>
    refine ⟨fun w => project_normal ha.unit _, fun w i => ?_⟩
    simp [transformation, ha.project_inner, tensor, diag, ite_mul]
  | succ l ih =>
    let Y := fun v => transformation j l (operator j v)
    have hY : Components (normal j.1) a Y (step (tensor l M) M) := ih.comp hc
    have he : ambientScalar l Y = scalar l (tensor l M) M := by
      rw [ambientScalar, scalar, hY.trace ha]
    refine ⟨fun w => ?_, fun w i => ?_⟩
    · change ⟪normal j.1,ambientScalar l Y • project (normal j.1) w - Y w⟫ = _
      rw [inner_sub_right, real_inner_smul_right, project_normal ha.unit, hY.normal, mul_zero,
        sub_zero]
    · change ⟪a i,ambientScalar l Y • project (normal j.1) w - Y w⟫ = _
      rw [inner_sub_right, real_inner_smul_right, ha.project_inner, hY.coord, he]
      simp only [tensor, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem symmetric_eq {j : SecondJet n} {a : Fin n → Ambient n}
    {κ : Fin n → ℝ} (ha : Frame (normal j.1) a)
    (hc : Components (normal j.1) a (operator j) (diag κ)) (m : ℕ) :
    symmetric j m = pk m κ := by
  cases m with
  | zero => rw [symmetric, pk_zero]
  | succ l =>
    have he : symmetric j (l + 1) = scalar l (tensor l (diag κ)) (diag κ) := by
      rw [symmetric, ambientScalar, scalar,
        ((transformation_components ha hc l).comp hc).trace ha]
    rw [he, tensor_diag, scalar_diag]

/-- The eigenvalue polynomial computed from the radial two-jet agrees
with the one computed in the principal frame of the original embedding. -/
theorem symmetric_at (h : Regular W z t) (hw : SolvesAt k φ W t)
    (hb : ∀ u : Directions n, radius W z t u.val ∈ Icc (2 * P.δ) P.D)
    (u : Directions n) (m : ℕ) :
    symmetric (dataAt (radius W z t) u) m = pk m ((W t).κ (label W z t u)) := by
  obtain ⟨B,hp,hval,hg⟩ := translated_gauss h hw
  let v := (W t).ν (label W z t u)
  have he (w) : B.gauss ((W t).ν (label W z t w)).val = radius W z t w.val • w.val := by
    rw [(hg _).1, h.radial, add_sub_cancel_left]
  have hi (w : Directions n) : normal (argument (radius W z t) (B.gauss w.val)) = w.val := by
    obtain ⟨q, rfl⟩ := (angular_bijective h hw).2 w
    rw [Function.comp_apply, he, argument, unit_smul (h.positive q)]
    exact normal_at h q hb
  have hn : normal (dataAt (radius W z t) u).1 = v.val := normal_at h u hb
  have heig := eigen (v := v) (h.spatial u) (h.positive u) hp (he u) hi
  have hc := components hn heig
  have ha := Frame.of_basis B v
  rw [← hn] at ha hc
  rw [symmetric_eq ha hc]
  have h₁ := (hw.radii (label W z t u)).translate z
  rw [← funext hval] at h₁
  obtain ⟨σ, hσ⟩ := h₁.permutation (R := B.radii v) ⟨hp v,B.principal v⟩
  have hκ (i) : (W t).κ (label W z t u) i = (B.radii v (σ i))⁻¹ := by
    rw [← hσ, inv_inv]
  rw [funext hκ]
  exact (pk_perm m (fun i => (B.radii v i)⁻¹) σ).symm

end Shape
end ChristoffelMinkowski.Continuation.Radial
