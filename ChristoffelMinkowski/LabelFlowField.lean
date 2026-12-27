module

public import ChristoffelMinkowski.LabelFlowGeometry
public import ChristoffelMinkowski.SpacePath
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Tangential velocity in Gauss coordinates

Write G for the inverse Gauss map. We extend its tangent differential by
the identity on the normal line. For a solution of the scalar equation,
the tangential component of the time derivative of G is canceled by
the derivative along the moving normal.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}
open InnerProductSpace Space

def inverseGauss (f : Ambient n → ℝ) (x : Ambient n) :=
  f x • x + ((toDual ℝ (Ambient n)).symm (fderiv ℝ f x) - fderiv ℝ f x x • x)

def G (s : ℝ → Ambient n → ℝ) (t : ℝ) := inverseGauss (s t)

theorem gauss_eq {B : WeakLimit.Support (Ambient n) n} (he : B.s = s t) :
    G s t = B.gauss := by
  rw [G, ← he]
  rfl

theorem gauss_inner (s : ℝ → Ambient n → ℝ) (t : ℝ) (u : Directions n) :
    ⟪G s t u.val,u.val⟫ = s t u.val := by
  simp [G, inverseGauss, inner_add_left, inner_sub_left, real_inner_smul_left, toDual_symm_apply]

theorem ScalarSolution.smooth_G (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) : ContDiffAt ℝ ∞ (G s).uncurry (t,u.val) := by
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  have hd := smooth_dx (h.smooth t ht u)
  exact ((h.smooth t ht u).smul contDiffAt_snd).add
    ((L.contDiff.contDiffAt.comp _ hd).sub ((hd.clm_apply contDiffAt_snd).smul contDiffAt_snd))

theorem ScalarSolution.dt_inner (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) :
    ⟪u.val,dt (G s) t u.val⟫ = dt s t u.val := by
  have hd := (has_dt ((h.smooth_G ht u).differentiableAt (by simp))).inner ℝ
    (hasDerivAt_const _ u.val)
  simp only [gauss_inner, inner_zero_right, zero_add] at hd
  rw [real_inner_comm]
  exact hd.unique (has_dt ((h.smooth t ht u).differentiableAt (by simp)))

def radial (x : Ambient n) : Ambient n →L[ℝ] Ambient n :=
  (innerSL ℝ x).smulRight x

theorem smooth_radial (n : ℕ) : ContDiff ℝ ∞ (radial (n := n)) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (Ambient n) (Ambient n)).contDiff.comp
    (innerSL ℝ (E := Ambient n)).contDiff).clm_apply contDiff_id

/-- At each unit vector, L extends the tangent differential of G by the identity
on the normal line. -/
def L (s : ℝ → Ambient n → ℝ) (t : ℝ) (x : Ambient n) : Ambient n →L[ℝ] Ambient n :=
  (dx (G s) t x).comp (ContinuousLinearMap.id ℝ _ - radial x) + radial x

theorem L_apply (s : ℝ → Ambient n → ℝ) (t : ℝ) (x y : Ambient n) :
    L s t x y = dx (G s) t x (Newton.project x y) + ⟪x,y⟫ • x := rfl

theorem ScalarSolution.smooth_L (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) : ContDiffAt ℝ ∞ (L s).uncurry (t,u.val) := by
  have hr := (smooth_radial n).contDiffAt.comp (f := Prod.snd) (t,u.val) contDiffAt_snd
  exact ((smooth_dx (h.smooth_G ht u)).clm_comp (contDiffAt_const.sub hr)).add hr

theorem ScalarSolution.L_inner (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) (v : Ambient n) :
    ⟪u.val,L s t u.val v⟫ = ⟪u.val,v⟫ := by
  obtain ⟨B,he,_⟩ := h.model ht
  let w : Tangent u := ⟨Newton.project u.val v,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (Newton.project_normal (norm_eq_of_mem_sphere u) _)⟩
  have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B.derivative_tangent u w)
  rw [L_apply, dx, gauss_eq he, inner_add_right, hw, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one, zero_add]

theorem ScalarSolution.L_invertible (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) : (L s t u.val).IsInvertible := by
  obtain ⟨B,he,hB⟩ := h.model ht
  have hker (v : Ambient n) (hv : L s t u.val v = 0) : v = 0 := by
    have hn : ⟪u.val,v⟫ = 0 := by rw [← h.L_inner ht u v, hv, inner_zero_right]
    rw [L_apply, Newton.project, hn, zero_smul, sub_zero, add_zero, dx, gauss_eq he] at hv
    let w : Tangent u := ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
    have hw : B.dGauss u w = 0 := Subtype.ext hv
    exact congrArg Subtype.val ((B.dGauss_bijective hB u).1 (hw.trans (map_zero _).symm))
  let A := (L s t u.val).toLinearMap
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  exact ⟨(LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv, rfl⟩

/-- Remove the tangential motion of the inverse Gauss map. The factor
‖x‖² keeps the field tangent to every concentric sphere. -/
def field (s : ℝ → Ambient n → ℝ) (t : ℝ) (x : Ambient n) : Ambient n :=
  let v := (L s t x).inverse (dt (G s) t x)
  ⟪x,v⟫ • x - ⟪x,x⟫ • v

theorem field_tangent (s : ℝ → Ambient n → ℝ) (t : ℝ) (x : Ambient n) :
    ⟪x,field s t x⟫ = 0 := by
  simp only [field, inner_sub_right, real_inner_smul_right, mul_comm, sub_self]

theorem ScalarSolution.field_smooth (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) : ContDiffAt ℝ ∞ (field s).uncurry (t,u.val) := by
  have hv := ((h.L_invertible ht u).contDiffAt_map_inverse.comp (t,u.val)
    (h.smooth_L ht u)).clm_apply (smooth_dt (h.smooth_G ht u))
  exact ((contDiffAt_snd.inner ℝ hv).smul contDiffAt_snd).sub
    ((contDiffAt_snd.inner ℝ contDiffAt_snd).smul hv)

theorem ScalarSolution.cancel (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    (u : Directions n) :
    dt (G s) t u.val + dx (G s) t u.val (field s t u.val) = dt s t u.val • u.val := by
  let v := (L s t u.val).inverse (dt (G s) t u.val)
  have he : L s t u.val v = dt (G s) t u.val :=
    (h.L_invertible ht u).self_apply_inverse _
  have hn : ⟪u.val,v⟫ = dt s t u.val := by
    rw [← h.L_inner ht u v, he, h.dt_inner ht u]
  have hf : field s t u.val = - Newton.project u.val v := by
    change ⟪u.val,v⟫ • u.val - ⟪u.val,u.val⟫ • v = _
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, one_smul,
      Newton.project, neg_sub]
  rw [← he, L_apply, hf, map_neg, hn, add_right_comm, add_neg_cancel, zero_add]

theorem ScalarSolution.along (h : ScalarSolution k φ Z T z s) (ht : t ∈ Ico 0 T)
    {u : Directions n} {γ : ℝ → Ambient n} (he : γ t = u.val)
    (hd : HasDerivAt γ (field s t u.val) t) :
    HasDerivAt (fun r => z + G s r (γ r)) (dt s t u.val • u.val) t := by
  have hg := (h.smooth_G ht u).differentiableAt (by simp)
  have hf : HasFDerivAt (G s).uncurry (fderiv ℝ (G s).uncurry (t,u.val)) (t,γ t) := by
    rw [he]
    exact hg.hasFDerivAt
  have hγ := hf.comp_hasDerivAt (f := fun r => (r,γ r)) t (HasDerivAt.prodMk (hasDerivAt_id' t) hd)
  apply (hγ.const_add z).congr_deriv
  rw [← h.cancel ht u, has_dx hg, dt, ← map_add]
  simp

end ChristoffelMinkowski.LabelFlow
