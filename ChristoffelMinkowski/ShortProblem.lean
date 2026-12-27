module

public import ChristoffelMinkowski.ShortPerturbation

/-!
# A uniform lifespan for the scalar equation

The ellipticity constants, the size of the neighborhood on which the
cutoff is inactive, and the contraction estimates are chosen before the
individual initial support function.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f φ : Ambient n → ℝ}

structure Problem (α : ℝ≥0) (k : ℕ) (φ s f : Ambient n → ℝ) (T c C : ℝ) where
  data : Data k c C s f
  datum : WeakLimit.StrictData (area n) k φ
  pos : 0 < c
  exponent : 0 < α
  exponent_lt : α < 1
  time : 0 < T
  time_le : T ≤ 1
  density : 0 < floorDensity n k c
  M : ℝ
  R : ℝ
  K : ℝ
  L : ℝ
  ε : ℝ
  l : ℝ
  N : ℝ
  Z : States n α T
  W : Response n α T
  P : Nonlinear n α T
  A : Directions n → Array n
  b : States n α T → States n α T
  radius : R ≤ c / 2
  tube : Tube n k (floorDensity n k c) M R
  trace : Trace s M Z
  symbol : Symbol α l N A
  linearized : Linearized k s A
  solve : Solves A W
  model : LocalModel k (floorDensity n k c / 2) (M+1) P
  frozen : Contraction.Frozen P Z W K L
  scales : Contraction.Scales K L R ε
  term : Perturbation k φ f time Z R ε b

theorem uniform_time (hα : 0 < α) (hα₁ : α < 1) (hk : 0 < k) (hkn : k ≤ n)
    (hφ : WeakLimit.StrictData (area n) k φ) (hc : 0 < c) (hC : 0 < C) :
    ∃ T : ℝ, 0 < T ∧ ∀ s f : Ambient n → ℝ, Data k c C s f →
      Nonempty (Problem α k φ s f T c C) := by
  obtain ⟨M,hM,ht⟩ := state_bounds n hC hα hα₁.le
  obtain ⟨l,N,hl,hN,hs⟩ := uniform_symbol hkn hk hc hM.le
  obtain ⟨τ,K,hτ,hK,hW⟩ := state_solver n hα hα₁ hl hN.le
  have hd := floor_pos hkn hc
  obtain ⟨L,hL,hP⟩ := local_model n k (half_pos hd) hM.le
  obtain ⟨r,hr,hTube⟩ := tube_exists n k hd M
  obtain ⟨R,ε,hR,hε,hsc⟩ := Contraction.scales_exist hK hL
    (show 0 < min (c/2) r by positivity)
  have htube := hTube.mono (hR.trans (min_le_right _ _))
  obtain ⟨σ,hσ,hσ₁,hb⟩ := short_perturbation hφ (half_pos hd) (M+1) hC hα hα₁.le hε
  let T := min τ σ
  have hT : 0 < T := lt_min hτ hσ
  refine ⟨T,hT,fun s f h => ?_⟩
  obtain ⟨Z,hz,hZ⟩ := ht T s h.smooth
  have htr : Trace s M Z := ⟨hz,hZ⟩
  obtain ⟨A,hA,hlin⟩ := hs hT h Z htr
  obtain ⟨W,hw,hsolve⟩ := hW hT (min_le_left _ _) A hA
  obtain ⟨P,hp,hfr⟩ := hP α T
  obtain ⟨b,hterm⟩ := hb T hT (min_le_right _ _) f h.localBounds Z R
    fun _ hu => htr.near h hc.le htube hu
  exact ⟨⟨h,hφ,hc,hα,hα₁,hT,(min_le_right _ _).trans hσ₁,hd,M,R,K,L,ε,l,N,Z,W,P,A,b,
    hR.trans (min_le_left _ _),htube,htr,hA,hlin,hsolve,hp,hfr Z hZ W hw,hsc,hterm⟩⟩

namespace Problem

variable (D : Problem α k φ s f T c C) {Y : States n α T}

theorem inside_of_mem (h : Y ∈ closedBall D.Z D.R) :
    inside k (floorDensity n k c / 2) (D.M+1) Y :=
  D.trace.near D.data D.pos.le D.tube h

theorem initial_value (p) : D.P D.Z p = f p.val.space.val :=
  D.trace.state_value D.data D.pos.le D.tube D.scales.Rpos.le D.model p

theorem local_value (h : Y ∈ closedBall D.Z D.R) (p) :
    D.P Y p = localSpeed k (Y p) := D.model.value _ _ (D.inside_of_mem h p)

theorem angular_value (Y : States n α T) (x : Directions n) (t : Icc (0:ℝ) T)
    {g : Ambient n → ℝ} (hg : ContDiffAt ℝ 2 g x.val)
    (he : Y (slabMk x t) = variation g x.val) :
    fderiv ℝ D.P D.Z Y (slabMk x t) = angular (D.A x) g x.val :=
  D.trace.angular D.data D.pos.le D.tube D.scales.Rpos.le D.model D.linearized Y x t hg he

include D in
theorem smooth_s (x : Directions n) : ContDiffAt ℝ 2 s x.val :=
  (D.data.smooth.sphere x).of_le (by simp)

include D in
theorem smooth_f (x : Directions n) : ContDiffAt ℝ 2 f x.val :=
  (D.data.localBounds.sphere x).of_le (by simp)

include D in
theorem smooth_ψ (x : Directions n) : ContDiffAt ℝ 2 (prescribed k φ) x.val :=
  (prescribed_smooth D.datum x).of_le (by simp)

def increment (D : Problem α k φ s f T c C) (Y : States n α T) :=
  seed f (prescribed k φ) (mu k φ D.time Y)

theorem increment_smooth (Y : States n α T) (x : Directions n) (t : ℝ) :
    ContDiffAt ℝ 2 (D.increment Y t) x.val :=
  seed_smooth (D.smooth_f x) (D.smooth_ψ x) _ _

theorem increment_value (h : Y ∈ closedBall D.Z D.R) (x : Directions n) (t : Icc (0:ℝ) T) :
    D.b Y (slabMk x t) = variation (D.increment Y t) x.val := by
  rw [D.term.value Y h,time_slabMk,space_slabMk,increment,
    seed_value (D.smooth_f x) (D.smooth_ψ x)]

end Problem

end ChristoffelMinkowski.Short

