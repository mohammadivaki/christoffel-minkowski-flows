module

public import ChristoffelMinkowski.CabreSymbol

/-!
# Variation of the coefficients at a fixed Hessian

On a closed patch the transport of the tangent frame to the normal
is smooth. A compact set of first derivatives, ray lengths and
Hessians contains every evaluation used in (6.4). The Lipschitz bound
for this evaluation is independent of the smallest principal curvature.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular

open Spherical Pinching TauCeti.PDE ChristoffelMinkowski.Parabolic
open RadialSlice FirstOrder

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {u y : Directions n} {p q v X N : Ambient n} {P : Continuation.Bounds}
    {a b : Fin n → Ambient n} {I : Set ℝ} {l L U B C K H β : ℝ}


open InnerProductSpace

abbrev Input (n : ℕ) :=
  (Ambient n × (Fin n → Ambient n)) × (FirstJet n × ℝ) × Form n

def domain (n : ℕ) (P : Continuation.Bounds) (C : ℝ) : Set (Input n) :=
  ((sphere 0 1 ×ˢ closedBall 0 1) ×ˢ ((jets n P C ×ˢ Icc (1/2) 2) ×ˢ closedBall 0 (4*C))) ∩
    {q | dist q.2.1.1.1 q.1.1 ≤ 1/2}

theorem domain_compact (n : ℕ) (P : Continuation.Bounds) (C : ℝ) :
    IsCompact (domain n P C) := by
  have : ProperSpace (Form n) := FiniteDimensional.proper ℝ (Form n)
  have hc : IsCompact (jets n P C) :=
    (isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  exact (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).prod
    ((hc.prod isCompact_Icc).prod (isCompact_closedBall _ _))).inter_right
    (isClosed_le (by fun_prop) continuous_const)

def evaluate (p : Input n) : Mat n :=
  let j := p.2.1.1
  let N := Shape.normal j
  let b := transport p.1.1 N p.1.2
  fun i k => ⟪j.1,N⟫ / j.2.1 * (⟪b i,b k⟫ - ⟪j.1,b i⟫ * ⟪j.1,b k⟫) -
    ⟪j.1,N⟫ * p.2.1.2^2 / j.2.1^2 * p.2.2 (b i) (b k)

attribute [local fun_prop] ContDiffAt.inner

theorem smooth {x : Input n} (hx : x ∈ domain n P C) :
    ContDiffAt ℝ ∞ evaluate x := by
  let J := fun q : Input n => q.2.1.1
  let N := fun q : Input n => Shape.normal (J q)
  let A := fun q : Input n => transport q.1.1 (N q) q.1.2
  have hj : J x ∈ jets n P C := hx.1.2.1.1
  have hu : (J x).1 ∈ sphere (0 : Ambient n) 1 := hj.1
  have hr : 0 < (J x).2.1 := (mul_pos zero_lt_two P.radius_pos).trans_le hj.2.1.1
  have hn : ContDiffAt ℝ ∞ N x :=
    (Shape.normal_smooth hu hr).comp (f := J) x (by unfold J; fun_prop)
  have he : ‖N x‖ = 1 := by simpa [N,Shape.normal] using unit_mem (normalVector_ne hu hr)
  have hd : 1 + ⟪x.1.1,N x⟫ ≠ 0 := transport_denominator (jet_angle hu hr) he hx.2
  have ha (i : Fin n) : ContDiffAt ℝ ∞ (fun q => A q i) x := by
    unfold A transport
    fun_prop (disch := assumption)
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k => ?_
  have hQ : ContDiffAt ℝ ∞ (fun q : Input n => q.2.2 (A q i) (A q k)) x :=
    (contDiffAt_snd.snd.clm_apply (ha i)).clm_apply (ha k)
  have hJ : ContDiffAt ℝ ∞ J x := by unfold J; fun_prop
  have h₁ := hr.ne'
  have h₂ := pow_ne_zero 2 hr.ne'
  change ContDiffAt ℝ ∞ (fun q : Input n =>
    ⟪(J q).1,N q⟫ / (J q).2.1 *
      (⟪A q i,A q k⟫ - ⟪(J q).1,A q i⟫ * ⟪(J q).1,A q k⟫) -
    ⟪(J q).1,N q⟫ * q.2.1.2^2 / (J q).2.1^2 * q.2.2 (A q i) (A q k)) x
  apply ContDiffAt.sub
  · fun_prop (disch := assumption)
  exact ContDiffAt.mul (by fun_prop (disch := assumption)) hQ

def Evaluation (n : ℕ) (P : Continuation.Bounds) (C K : ℝ) :=
  ∀ p ∈ domain n P C, ∀ q ∈ domain n P C, dist (evaluate p) (evaluate q) ≤ K * dist p q

theorem evaluation (n : ℕ) (P : Continuation.Bounds) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ Evaluation n P C K := by
  have hl : LocallyLipschitzOn (domain n P C) evaluate := by
    intro x hx
    obtain ⟨K,s,hm,hk⟩ := ((smooth hx).of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := evaluate (n := n)) (s := domain n P C) (domain_compact n P C) hl
  exact ⟨K,K.coe_nonneg,LipschitzOnWith.dist_le_mul (f := evaluate (n := n))
    (s := domain n P C) (K := K) hK⟩

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
