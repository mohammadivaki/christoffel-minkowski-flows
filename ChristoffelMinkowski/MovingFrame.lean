module

public import ChristoffelMinkowski.FinitePinching
public import ChristoffelMinkowski.MatrixSpeed
public import ChristoffelMinkowski.SpacePath
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Shape operator and the time derivative of an embedding

A change from a principal frame to moving coordinates determines the
metric and the mixed Weingarten matrix. Along a fixed parameter curve
we differentiate the velocity in space and commute space and time.
Orthogonality then determines the tangential components of the time
derivative of the normal.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation Pinching Evolution

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T t : ℝ}
    {x : Fin n → ℝ} {M : Entries n} {e : Fin n → Ambient n}

def MovingBasis (x : Fin n → ℝ) (M : Entries n) (e : Fin n → Ambient n) : Prop :=
  ∃ R U : Square n, R * U = 1 ∧ Matrix.of M * R = R * Matrix.diagonal x ∧
    ∀ i j, ⟪e i, e j⟫ = ∑ p, R i p * R j p

namespace MovingBasis
open Finset

theorem principal (h : MovingBasis x M e) : PrincipalMatrix x M := by
  obtain ⟨R, U, hu, hm, _⟩ := h
  exact ⟨R, U, hu, hm⟩

theorem trace (h : MovingBasis x M e) : ∑ i, M i i = ∑ i, x i := by
  obtain ⟨R, U, hu, hm, _⟩ := h
  change (Matrix.of M).trace = _
  calc
    _ = (Matrix.of M * R * U).trace := by rw [mul_assoc, hu, mul_one]
    _ = _ := by rw [hm, Matrix.trace_mul_cycle, mul_eq_one_comm.mp hu, one_mul, Matrix.trace_diagonal]

private theorem mixed (R : Square n) (hm : Matrix.of M * R = R * Matrix.diagonal x)
    (he : ∀ i j, ⟪e i, e j⟫ = ∑ p, R i p * R j p) (i j : Fin n) :
    ⟪∑ l, M i l • e l, e j⟫ = ∑ p, x p * R i p * R j p := by
  simp only [sum_inner, real_inner_smul_left, he, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  have hh : ∑ l, M i l * R l p = R i p * x p := by
    change (Matrix.of M * R) i p = _
    rw [hm, Matrix.mul_diagonal]
  rw [hh, mul_comm (R i p)]

theorem symmetric (h : MovingBasis x M e) (i j : Fin n) :
    ⟪∑ l, M i l • e l, e j⟫ = ⟪∑ l, M j l • e l, e i⟫ := by
  obtain ⟨R, _, _, hm, he⟩ := h
  rw [mixed R hm he, mixed R hm he]
  exact sum_congr rfl fun _ _ => by ring

theorem components (h : MovingBasis x M e) (i : Fin n) : ∃ v : Fin n → ℝ,
    ⟪e i,e i⟫ = ∑ j, (v j)^2 ∧ (∑ j, M i j * ⟪e i,e j⟫) = ∑ j, x j * (v j)^2 := by
  obtain ⟨R, _, _, hm, he⟩ := h
  refine ⟨R i, by simp only [he, sq], ?_⟩
  simpa only [sum_inner, real_inner_smul_left, real_inner_comm _ (e i), sq, mul_assoc]
    using mixed R hm he i i

end MovingBasis

namespace Motion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → ℝ → E}

theorem mixed (hg : ContDiffAt ℝ 2 g.uncurry (t,0)) :
    ∃ V, HasDerivAt (fun s => deriv (g s) 0) V t ∧
      HasDerivAt (fun r => deriv (fun s => g s r) t) V 0 := by
  have hx : ContDiffAt ℝ 1 (Space.dx g).uncurry (t,0) := by
    let G := fun (p : ℝ × ℝ) y => g p.1 y
    have hc : ContDiffAt ℝ 2 G.uncurry ((t,0),0) :=
      hg.comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.2)) ((t,0),0)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact ContDiffAt.fderiv (x₀ := (t,0)) (f := G) (g := Prod.snd)
      (m := 1) hc contDiffAt_snd (by norm_num)
  have ha := Space.has_dt (g := Space.dx g) (hx.differentiableAt one_ne_zero)
  have hd : ContDiffAt ℝ 1 (Space.dt g).uncurry (t,0) :=
    (hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hb : ContDiffAt ℝ 1 (Space.dt g t) 0 :=
    hd.comp (f := fun r => (t,r)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨Space.dx (Space.dt g) t 0 1, ?_, ?_⟩
  · have hh := ha.clm_apply (hasDerivAt_const t (1 : ℝ))
    rw [Space.dt_dx hg, map_zero, add_zero] at hh
    exact hh
  refine (hb.differentiableAt (by simp)).hasDerivAt.congr_of_eventuallyEq ?_
  have hnear : Tendsto (fun r : ℝ => (t,r)) (𝓝 0) (𝓝 (t,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hg1 : ContDiffAt ℝ 1 g.uncurry (t,0) := hg.of_le (by norm_num)
  filter_upwards [hnear.eventually (hg1.eventually (by simp))] with r hr
  exact (Space.has_dt (g := g) (hr.differentiableAt (by norm_num))).deriv

def normal (W : ℝ → Slice n) (s : ℝ) (y : Directions n) := ((W s).ν y).val

def multiplierAt (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (s : ℝ) :=
  multiplier (area n) k (W s).p (fun v => φ v.val)

def signed (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (s : ℝ) (y : Directions n) :=
  multiplierAt k φ W s * normalRoot k φ (normal W s y) - curvatureSpeed k ((W s).κ y)

theorem position (h : SolvesAt k φ W t) (y : Directions n) :
    HasDerivAt (fun s => (W s).X y) (signed k φ W t y • normal W t y) t := by
  have hh := h.regular.derivative.self_of_nhds y
  rw [h.motion] at hh
  simpa [signed, normalRoot, multiplierAt, velocity, normal] using hh

theorem tangent (h : SolvesAt k φ W t) {c : ℝ → Directions n} {v : Ambient n}
    (hc : HasDerivAt (fun r => (W t).X (c r)) v 0) : ⟪normal W t (c 0), v⟫ = 0 := by
  have hm : IsLocalMax (fun r => ⟪(W t).X (c r), normal W t (c 0)⟫) 0 :=
    Eventually.of_forall fun r => h.outward.supporting (c 0) (c r)
  rw [real_inner_comm]
  simpa using hm.hasDerivAt_eq_zero (hc.inner ℝ (hasDerivAt_const 0 (normal W t (c 0))))

variable {c : ℝ → Directions n} {V : Ambient n} {d : ℝ}

def positionCurve (W : ℝ → Slice n) (c : ℝ → Directions n) (s r : ℝ) :=
  (W s).X (c r)

def normalCurve (W : ℝ → Slice n) (c : ℝ → Directions n) (s r : ℝ) :=
  normal W s (c r)

theorem signed_derivative (hd : WeakLimit.StrictData (area n) k φ)
    {H : ℝ → Entries n} {U : Entries n}
    (hH : ∀ᶠ r in 𝓝 (0 : ℝ), PrincipalMatrix ((W t).κ (c r)) (H r))
    (hM : HasDerivAt H U 0) (hV : HasDerivAt (normalCurve W c t) V 0)
    (hf : DifferentiableAt ℝ (matrixSpeed k) (H 0)) :
    HasDerivAt (fun r => signed k φ W t (c r))
      (multiplierAt k φ W t * fderiv ℝ (normalRoot k φ) (normal W t (c 0)) V -
        fderiv ℝ (matrixSpeed k) (H 0) U) 0 := by
  have hn : DifferentiableAt ℝ (normalRoot k φ) (normalCurve W c t 0) :=
    (normalRoot_smooth hd ((W t).ν (c 0))).differentiableAt (by simp)
  have hc := (hn.hasFDerivAt.comp_hasDerivAt 0 hV).const_mul (multiplierAt k φ W t)
  refine (hc.sub (hf.hasFDerivAt.comp_hasDerivAt 0 hM)).congr_of_eventuallyEq ?_
  filter_upwards [hH] with r hr
  simp only [Pi.sub_apply, signed, Function.comp_apply, hr.speed_eq, normalCurve]

theorem time_tangent (h : SolvesAt k φ W t)
    (hs : ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0))
    (hV : HasDerivAt (normalCurve W c t) V 0)
    (hg : HasDerivAt (fun r => signed k φ W t (c r)) d 0) :
    HasDerivAt (fun s => deriv (positionCurve W c s) 0)
      (d • normal W t (c 0) + signed k φ W t (c 0) • V) t := by
  obtain ⟨v,hv,hv'⟩ := mixed hs
  have he : (fun r => deriv (fun s => positionCurve W c s r) t) =
      fun r => signed k φ W t (c r) • normalCurve W c t r :=
    funext fun r => (position h (c r)).deriv
  rw [he] at hv'
  exact hv.congr_deriv (hv'.unique ((hg.fun_smul hV).congr_deriv (add_comm _ _)))

theorem normal_gradient (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T)
    (hs : ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0))
    (hn : DifferentiableAt ℝ (fun s => normal W s (c 0)) t)
    {v : Ambient n} (hv : HasDerivAt (positionCurve W c t) v 0)
    (hV : HasDerivAt (normalCurve W c t) V 0)
    (hg : HasDerivAt (fun r => signed k φ W t (c r)) d 0) :
    ⟪deriv (fun s => normal W s (c 0)) t, v⟫ = -d := by
  have hh := time_tangent (hw t (Ioo_subset_Ico_self ht)) hs hV hg
  have hd : HasDerivAt (fun s => ⟪normal W s (c 0), deriv (positionCurve W c s) 0⟫) 0 t := by
    refine (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_
    have hs' : ContDiffAt ℝ 1 (positionCurve W c).uncurry (t,0) := hs.of_le (by norm_num)
    have hnear : Tendsto (fun s : ℝ => (s,(0 : ℝ))) (𝓝 t) (𝓝 (t,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hnear.eventually (hs'.eventually (by simp)), Ioo_mem_nhds ht.1 ht.2] with s hsm hst
    have hc : ContDiffAt ℝ 1 (positionCurve W c s) 0 :=
      hsm.comp (f := fun r => (s,r)) 0 (contDiffAt_const.prodMk contDiffAt_id)
    exact tangent (hw s (Ioo_subset_Ico_self hst)) (c := c) (hc.differentiableAt one_ne_zero).hasDerivAt
  have hu : ⟪normal W t (c 0), V⟫ = 0 := by
    have hu' : HasDerivAt (fun r => ⟪normalCurve W c t r, normalCurve W c t r⟫) 0 0 := by
      refine (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      simp [normalCurve, normal]
    have he := (hV.inner ℝ hV).unique hu'
    rw [real_inner_comm V] at he
    change ⟪normalCurve W c t 0, V⟫ = 0
    rw [real_inner_comm]
    linarith
  have he := (hn.hasDerivAt.inner ℝ hh).unique hd
  have hu' : ⟪normal W t (c 0), normal W t (c 0)⟫ = 1 := by simp [normal]
  simp only [hv.deriv, inner_add_right, real_inner_smul_right, hu', hu, mul_zero, mul_one, add_zero] at he
  linarith

end Motion
end ChristoffelMinkowski.Spherical
