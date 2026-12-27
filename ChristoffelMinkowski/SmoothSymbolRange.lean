module

public import ChristoffelMinkowski.SmoothSymbolElliptic
import TauCeti.Topology.Compactness.Compact

/-!
# Compact range of the jets

We adjoin an orthonormal principal frame and a vector of principal
curvatures to the bounded jets on the closed annulus. The conditions
on these auxiliary variables are closed. Projection onto the jets
therefore gives a compact set even at multiple principal curvatures.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

variable {C l L : ℝ} {K : Set (Fin n → ℝ)} {κ : Fin n → ℝ}

def box (n : ℕ) (P : Continuation.Bounds) (C : ℝ) : Set (Jets (n+1)) :=
  (closedBall 0 2 ∩ {x | 1/2 ≤ ‖x‖}) ×ˢ (Icc (-P.M) P.M ×ˢ
    (Icc (2 * P.δ) P.D ×ˢ (closedBall 0 (2*C) ×ˢ closedBall 0 (4*C))))

theorem box_compact (n : ℕ) (P : Continuation.Bounds) (C : ℝ) :
    IsCompact (box n P C) := by
  have : ProperSpace (MatField (n+1)) := FiniteDimensional.proper ℝ _
  exact ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)).prod
    (isCompact_Icc.prod (isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))))

theorem box_size (hq : q ∈ box n P C) : ‖q.1‖ ∈ Icc (1/2:ℝ) 2 :=
  ⟨hq.1.2,by simpa only [mem_closedBall,dist_zero_right] using hq.1.1⟩

theorem box_valid (hq : q ∈ box n P C) : valid q :=
  ⟨norm_pos_iff.mp ((show (0:ℝ) < 1/2 by norm_num).trans_le (box_size hq).1),
    (mul_pos zero_lt_two P.radius_pos).trans_le hq.2.2.1.1⟩

abbrev Enlarged (n : ℕ) := Jets (n+1) × (Fin n → Ambient n) × (Fin n → ℝ)
abbrev Values (n : ℕ) := (Fin n → ℝ) × Mat n × Mat n × (Fin n → ℝ) × ℝ

def constraints (ε : ℝ) (p : Enlarged n) : Values n :=
  let q := p.1
  let a := p.2.1
  let κ := p.2.2
  ((fun i => ⟪normal q,a i⟫), (fun i j => ⟪a i,a j⟫),
    components (form q) a - Newton.diag κ, (fun i => κ i - ε * ∑ j, κ j), theta q)

def target (n : ℕ) (P : Continuation.Bounds) : Set (Values n) :=
  {0} ×ˢ ({fun i j => if i = j then 1 else 0} ×ˢ ({0} ×ˢ (Ici 0 ×ˢ Ici (cosine P))))

theorem target_closed (n : ℕ) (P : Continuation.Bounds) : IsClosed (target n P) :=
  isClosed_singleton.prod (isClosed_singleton.prod
    (isClosed_singleton.prod (isClosed_Ici.prod isClosed_Ici)))

def enlarged (P : Continuation.Bounds) (C : ℝ) (K : Set (Fin n → ℝ)) : Set (Enlarged n) :=
  (box n P C ×ˢ (closedBall 0 1 ×ˢ K)) ∩ constraints P.ε ⁻¹' target n P

def jets (P : Continuation.Bounds) (C : ℝ) (K : Set (Fin n → ℝ)) : Set (Jets (n+1)) :=
  Prod.fst '' enlarged P C K

theorem constraints_continuous (P : Continuation.Bounds) (C : ℝ) (K : Set (Fin n → ℝ)) :
    ContinuousOn (constraints P.ε) (box n P C ×ˢ (closedBall 0 1 ×ˢ K)) := by
  intro p hp
  have hq := box_valid hp.1
  have hn : ContinuousAt (fun p : Enlarged n => normal p.1) p :=
    hq.normal_smooth.continuousAt.comp continuousAt_fst
  have hf : ContinuousAt (fun p : Enlarged n => form p.1) p :=
    hq.form_smooth.continuousAt.comp continuousAt_fst
  have hθ : ContinuousAt (fun p : Enlarged n => theta p.1) p :=
    hq.theta_smooth.continuousAt.comp continuousAt_fst
  have ha (i : Fin n) : ContinuousAt (fun p : Enlarged n => p.2.1 i) p := by fun_prop
  have hd : ContinuousAt (fun p : Enlarged n => Newton.diag p.2.2) p := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    by_cases h : i = j <;> simp only [Newton.diag,h,ite_false,ite_true] <;> fun_prop
  have hm : ContinuousAt (fun p : Enlarged n => components (form p.1) p.2.1) p :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
      (hf.clm_apply (ha i)).clm_apply (ha j)
  exact ((continuousAt_pi.mpr fun i => hn.inner (ha i)).prodMk
    ((continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (ha i).inner (ha j)).prodMk
      ((hm.sub hd).prodMk ((show ContinuousAt (fun p : Enlarged n => fun i =>
        p.2.2 i - P.ε * ∑ j, p.2.2 j) p by fun_prop).prodMk hθ)))).continuousWithinAt

theorem jets_compact (P : Continuation.Bounds) (C : ℝ) (hc : IsCompact K) :
    IsCompact (jets P C K) :=
  by
    have hu : IsCompact (box n P C ×ˢ (closedBall (0 : Fin n → Ambient n) 1 ×ˢ K)) :=
      (box_compact n P C).prod ((isCompact_closedBall _ _).prod hc)
    have he : IsCompact (enlarged P C K) :=
      IsCompact.inter_preimage hu (constraints_continuous P C K) (target_closed n P)
    exact he.image continuous_fst

theorem jets_mem (hq : q ∈ box n P C) (h : Diagonal q a κ) (hκ : κ ∈ K)
    (hp : ∀ i, P.ε * (∑ j, κ j) ≤ κ i) (hc : cosine P ≤ theta q) : q ∈ jets P C K := by
  have ha : a ∈ closedBall (0 : Fin n → Ambient n) 1 := by
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (h.frame.norm_dir i).le
  refine ⟨(q,a,κ),⟨⟨hq,ha,hκ⟩,?_⟩,rfl⟩
  exact ⟨funext h.frame.normal,funext fun i => funext (h.frame.orth i),
    sub_eq_zero.mpr h.matrix,fun i => sub_nonneg.mpr (hp i),hc⟩

theorem jets_spec (h : q ∈ jets P C K) :
    q ∈ box n P C ∧ cosine P ≤ theta q ∧ ∃ a : Fin n → Ambient n, ∃ κ ∈ K,
      Diagonal q a κ ∧ ∀ i, P.ε * (∑ j, κ j) ≤ κ i := by
  obtain ⟨⟨q,a,κ⟩,⟨⟨hq,_,hκ⟩,hs⟩,rfl⟩ := h
  obtain ⟨hn,ho,hm,hp,hc⟩ := hs
  have hh := box_valid hq
  have ha : TangentFrame (normal q) a :=
    ⟨by rw [real_inner_self_eq_norm_sq,hh.normal_norm,one_pow],
      fun i => congrFun hn i,fun i j => congrFun (congrFun ho i) j⟩
  exact ⟨hq,hc,a,κ,hκ,⟨hh,ha.toNewton,sub_eq_zero.mp hm⟩,fun i => sub_nonneg.mp (hp i)⟩

theorem setting (hd : WeakLimit.StrictData (area n) k φ)
    (hB : BellmanChart.Bounds n k P.ε l L) (C : ℝ)
    (hc : IsCompact K) (hp : ∀ κ ∈ K, ∀ i, 0 < κ i) {β : ℝ} (hβ : β ∈ Ioo (0:ℝ) 1) :
    Setting (tube n) (jets P C K) (op k φ) β (Annular.lam P l) (upperBound P l L) := by
  refine ⟨tube_open n,jets_compact P C hc,⟨domain n k,domain_open n k,?_,?_⟩,
    hβ,Annular.lam_pos P hB.lower,upperBound_le P hB.lower L,?_⟩
  · intro q hq
    obtain ⟨_,_,a,κ,hκ,h,_⟩ := jets_spec hq
    exact h.mem (hp κ hκ) k
  · exact fun _ hq => (op_smooth hd hq).contDiffWithinAt
  · intro q hq
    obtain ⟨hb,ha,a,κ,hκ,h,hk⟩ := jets_spec hq
    exact h.elliptic hd hB ⟨hp κ hκ,hk⟩ ha (box_size hb) hb.2.2.1

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
