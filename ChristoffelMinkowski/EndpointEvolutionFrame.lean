module

public import ChristoffelMinkowski.TubeChart
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Time derivatives at the initial hypersurface

The signed distance gradient extends the normal smoothly across time zero.
The equation, the unit normal identity and tangency are used only for
nonnegative times. Equality on this half interval determines the derivatives
of the smooth extensions at the endpoint.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Endpoint
open Continuation Pinching Evolution Motion

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T t : ℝ}
    {y : Directions n} {c : ℝ → Directions n}

/-- The restriction to nonnegative times of the germ of a classical solution. -/
structure Time (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (t : ℝ) : Prop where
  nonnegative : 0 ≤ t
  near : ∀ᶠ s in 𝓝[Ici 0] t, SolvesAt k φ W s

namespace Time

theorem of_interval (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ico 0 T) : Time k φ W t := by
  refine ⟨ht.1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with s hs hst
  exact hw s ⟨hs,hst⟩

variable (h : Time k φ W t)
include h

theorem solves : SolvesAt k φ W t := h.near.self_of_nhdsWithin h.nonnegative

theorem right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {d : E} (hf : HasDerivAt f d t) (he : g =ᶠ[𝓝[Ici 0] t] f) :
    HasDerivWithinAt g d (Ici 0) t :=
  hf.hasDerivWithinAt.congr_of_eventuallyEq he (he.self_of_nhdsWithin h.nonnegative)

theorem agree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {a b : E} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t)
    (he : f =ᶠ[𝓝[Ici 0] t] g) : a = b :=
  (uniqueDiffOn_Ici 0 t h.nonnegative).eq_deriv _ hf.hasDerivWithinAt (h.right hg he)

end Time

/-- Smooth extension obtained from the support of the given position.
The values of the recorded normal at negative times play no role. -/
def normalExt (W : ℝ → Slice n) (s : ℝ) (z : Directions n) :=
  Signed.N W s ((W s).X z)

def normalTime (W : ℝ → Slice n) (t : ℝ) (z : Directions n) :=
  deriv (fun s => normalExt W s z) t

def normalAlong (W : ℝ → Slice n) (c : ℝ → Directions n) (s r : ℝ) :=
  normalExt W s (c r)

namespace Time
variable (h : Time k φ W t)
include h

theorem extension (z : Directions n) : normalExt W t z = normal W t z :=
  (Signed.on_surface h.solves z).2

theorem same (z : Directions n) :
    (fun s => normal W s z) =ᶠ[𝓝[Ici 0] t] fun s => normalExt W s z :=
  h.near.mono fun _ hs => (Signed.on_surface hs z).2.symm

theorem smooth_along (hc : ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0)) :
    ContDiffAt ℝ 2 (normalAlong W c).uncurry (t,0) :=
  ((Signed.smooth_N h.solves (c 0)).of_le (m := 2) (by simp)).comp
    (f := fun p : ℝ × ℝ => (p.1,positionCurve W c p.1 p.2)) (t,0)
    (contDiffAt_fst.prodMk hc)

theorem normal_deriv (z : Directions n) :
    HasDerivAt (fun s => normalExt W s z) (normalTime W t z) t := by
  have hc : DifferentiableAt ℝ (fun s => (s,(W s).X z)) t :=
    differentiableAt_id.prodMk (position h.solves z).differentiableAt
  exact (((Signed.smooth_N h.solves z).differentiableAt (by simp)).comp t hc).hasDerivAt

theorem right_normal (z : Directions n) :
    HasDerivWithinAt (fun s => normal W s z) (normalTime W t z) (Ici 0) t :=
  h.right (h.normal_deriv z) (h.same z)

theorem perpendicular (z : Directions n) : ⟪normalTime W t z, normal W t z⟫ = 0 := by
  have he := h.agree ((h.normal_deriv z).inner ℝ (h.normal_deriv z))
    (hasDerivAt_const _ (1 : ℝ)) (by
      filter_upwards [h.same z] with s hs
      simp only [← hs]
      simp [normal])
  rw [h.extension z, real_inner_comm (normalTime W t z)] at he
  linarith

theorem tangent_near (hc : ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0)) :
    ∀ᶠ s in 𝓝[Ici 0] t, ⟪normal W s (c 0), deriv (positionCurve W c s) 0⟫ = 0 := by
  have hs : ContDiffAt ℝ 1 (positionCurve W c).uncurry (t,0) := hc.of_le (by norm_num)
  have he : Tendsto (fun s : ℝ => (s,(0 : ℝ))) (𝓝 t) (𝓝 (t,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.near,eventually_nhdsWithin_of_eventually_nhds
    (he.eventually (hs.eventually (by simp)))] with s hst hsm
  have hx : ContDiffAt ℝ 1 (positionCurve W c s) 0 :=
    hsm.comp (f := fun r => (s,r)) 0 (contDiffAt_const.prodMk contDiffAt_id)
  exact tangent hst (c := c) (hx.differentiableAt one_ne_zero).hasDerivAt

/-- Differentiate tangency in time and the prescribed velocity in space. -/
theorem normal_gradient {v V : Ambient n} {d : ℝ}
    (hs : ContDiffAt ℝ 2 (positionCurve W c).uncurry (t,0))
    (hv : HasDerivAt (positionCurve W c t) v 0)
    (hV : HasDerivAt (normalCurve W c t) V 0)
    (hg : HasDerivAt (fun r => signed k φ W t (c r)) d 0) :
    ⟪normalTime W t (c 0), v⟫ = -d := by
  have hh := time_tangent h.solves hs hV hg
  have hu : ⟪normal W t (c 0), V⟫ = 0 := by
    have hu' : HasDerivAt (fun r => ⟪normalCurve W c t r, normalCurve W c t r⟫) 0 0 := by
      refine (hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      simp [normalCurve, normal]
    have he := (hV.inner ℝ hV).unique hu'
    rw [real_inner_comm V] at he
    change ⟪normalCurve W c t 0, V⟫ = 0
    rw [real_inner_comm]
    linarith
  have he := h.agree ((h.normal_deriv (c 0)).inner ℝ hh) (hasDerivAt_const _ (0 : ℝ)) (by
    filter_upwards [h.same (c 0), h.tangent_near hs] with s hn he
    exact (congrArg (fun z => ⟪z,deriv (positionCurve W c s) 0⟫) hn.symm).trans he)
  have hu' : ⟪normal W t (c 0), normal W t (c 0)⟫ = 1 := by simp [normal]
  simp only [h.extension, hv.deriv, inner_add_right, real_inner_smul_right, hu', hu,
    mul_zero, mul_one, add_zero] at he
  linarith

end Time

open TemporalBasis Finset in
/-- Moving coordinates use the temporal projection of the two frames.
Only the values at nonnegative times are required to be geometric. -/
theorem temporal_matrix {e v : ℝ → Fin n → Ambient n} {κ : ℝ → Fin n → ℝ}
    {u : ℝ → Ambient n} {L : ℝ → (Ambient n →L[ℝ] Ambient n)}
    (he : ∀ i, DifferentiableAt ℝ (fun s => e s i) t)
    (hv : ∀ i, DifferentiableAt ℝ (fun s => v s i) t)
    (ho : ∀ i j, ⟪e t i,e t j⟫ = if i = j then 1 else 0)
    (h₀ : ∀ i, v t i = κ t i • e t i)
    (hs : ∀ᶠ s in 𝓝[Ici 0] t, ⟪u s,u s⟫ = 1 ∧ (∀ i, ⟪u s,e s i⟫ = 0) ∧
      (∀ i, v s i = L s (e s i)) ∧ ∃ a : Fin n → Ambient n,
      (∀ i, ⟪u s,a i⟫ = 0) ∧ (∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0) ∧
      ∀ i, L s (a i) = κ s i • a i) :
    ∃ H : ℝ → Entries n, H t = diagonalMatrix (κ t) ∧
      (∀ i j, DifferentiableAt ℝ (fun s => H s i j) t) ∧
      ∀ᶠ s in 𝓝[Ici 0] t, MovingBasis (κ s) (H s) (e s) ∧ ∀ i, v s i = ∑ j, H s i j • e s j := by
  let A := fun s => TemporalBasis.pairing (e s) (e t)
  let B := fun s => TemporalBasis.pairing (v s) (e t)
  have he' (i j) : DifferentiableAt ℝ (fun s => A s i j) t :=
    (he i).inner ℝ (differentiableAt_const _)
  have hv' (i j) : DifferentiableAt ℝ (fun s => B s i j) t :=
    (hv i).inner ℝ (differentiableAt_const _)
  have he₀ : A t = 1 := by ext i j; exact ho i j
  have hn : (A t).det ≠ 0 := by rw [he₀, Matrix.det_one]; exact one_ne_zero
  refine ⟨fun s => B s * (A s)⁻¹, ?_, ?_, ?_⟩
  · have hh := Matrix.nonsing_inv_mul (A t) (isUnit_iff_ne_zero.mpr hn)
    rw [he₀, mul_one] at hh
    change B t * (A t)⁻¹ = Matrix.of (diagonalMatrix (κ t))
    rw [he₀, hh, mul_one]
    funext i j
    change ⟪v t i,e t j⟫ = _
    simp only [h₀,real_inner_smul_left,ho,Matrix.of_apply,diagonalMatrix,mul_ite,mul_one,mul_zero]
  · intro i j
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun p _ => (hv' i p).mul (TemporalBasis.inv he' hn p j)
  · filter_upwards [hs,eventually_nhdsWithin_of_eventually_nhds ((det he').continuousAt.eventually_ne hn)] with s h hd
    obtain ⟨hu,ht,hl,a,ha,ha',hl'⟩ := h
    exact representation (b := e t) hu ht hl ha ha' hl' hd

end ChristoffelMinkowski.Spherical.Endpoint
