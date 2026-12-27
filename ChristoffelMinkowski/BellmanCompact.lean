module

public import ChristoffelMinkowski.BellmanShifts

/-!
# Compact ranges of the radial coefficients

For a fixed matrix H we estimate the variation of the right-hand
side of (6.3) along a coordinate line. The variables that vary
are the first jet of the radius and the length of the ray before
normalization. A uniform bound on the second derivatives suffices.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching

open RadialSlice

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {u y : Directions n} {v w : Ambient n} {P : Continuation.Bounds} {e : Basis n}


open FirstOrder InnerProductSpace

variable {C K M τ : ℝ} {H : Mat n}

abbrev Input (n : ℕ) :=
  (Ambient n × (Fin n → Ambient n)) × (FirstJet n × ℝ) × Mat n

def evaluate (p : Input n) : Mat n :=
  let j := p.2.1.1
  let N := Shape.normal j
  shape p.1.1 j.1 N j.2.1 p.2.1.2 p.1.2 (transport p.1.1 N p.1.2) p.2.2

def domain (n : ℕ) (P : Continuation.Bounds) (C : ℝ) : Set (Input n) :=
  ((sphere 0 1 ×ˢ closedBall 0 1) ×ˢ ((jets n P C ×ˢ Icc 1 2) ×ˢ closedBall 0 C)) ∩
    {p | dist p.2.1.1.1 p.1.1 ≤ 1/2}

theorem domain_compact (n : ℕ) (P : Continuation.Bounds) (C : ℝ) :
    IsCompact (domain n P C) := by
  have hc : IsCompact (jets n P C) :=
    (isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  exact (((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).prod
    ((hc.prod isCompact_Icc).prod (isCompact_closedBall _ _))).inter_right
    (isClosed_le (by fun_prop) continuous_const)

theorem jet_angle {j : FirstJet n} (hu : j.1 ∈ sphere (0 : Ambient n) 1) (hr : 0 < j.2.1) :
    0 < ⟪j.1,Shape.normal j⟫ := by
  have hu' : ‖j.1‖ = 1 := by simpa using hu
  have hm : ⟪normalVector j, j.1⟫ = j.2.1 := by
    simp [normalVector,inner_sub_left,real_inner_smul_left,hu']
  rw [real_inner_comm,Shape.normal,unit,real_inner_smul_left,hm]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (normalVector_ne hu hr))) hr

attribute [local fun_prop] ContDiffAt.inner

theorem evaluate_smooth {p : Input n} (hp : p ∈ domain n P C) :
    ContDiffAt ℝ ∞ evaluate p := by
  let J := fun q : Input n => q.2.1.1
  let N := fun q : Input n => Shape.normal (J q)
  let A := fun q : Input n => transport q.1.1 (N q) q.1.2
  have hj : J p ∈ jets n P C := hp.1.2.1.1
  have hu : (J p).1 ∈ sphere (0 : Ambient n) 1 := hj.1
  have hr : 0 < (J p).2.1 := (mul_pos zero_lt_two P.radius_pos).trans_le hj.2.1.1
  have hn : ContDiffAt ℝ ∞ N p :=
    (Shape.normal_smooth hu hr).comp (f := J) p (by unfold J; fun_prop)
  have he : ‖N p‖ = 1 := by simpa [N,Shape.normal] using unit_mem (normalVector_ne hu hr)
  have hd : 1 + ⟪p.1.1,N p⟫ ≠ 0 := transport_denominator (jet_angle hu hr) he hp.2
  have ha (i : Fin n) : ContDiffAt ℝ ∞ (fun q => A q i) p := by
    unfold A transport
    fun_prop (disch := assumption)
  let Q := fun q : Input n => transition q.1.1 (J q).1 q.2.1.2 q.1.2 (A q)
  have hq (i j : Fin n) : ContDiffAt ℝ ∞ (fun q => Q q i j) p := by
    simp only [Q,transition,Matrix.of_apply,horizontal,J]
    fun_prop
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  have hH : ContDiffAt ℝ ∞ (fun q => congruence (Q q) q.2.2 i j) p := by
    simp only [congruence_apply]
    fun_prop
  change ContDiffAt ℝ ∞ (fun q : Input n =>
    shape q.1.1 (J q).1 (N q) (J q).2.1 q.2.1.2 q.1.2 (A q) q.2.2 i j) p
  simp only [shape,Pi.sub_apply,offset,leading,smul_apply,Pi.smul_apply,smul_eq_mul]
  apply ContDiffAt.sub
  · fun_prop (disch := exact hr.ne')
  refine ContDiffAt.mul ?_ hH
  have h₁ : (J p).2.1 ≠ 0 := hr.ne'
  have h₂ : (J p).2.1 ^ 2 ≠ 0 := pow_ne_zero _ hr.ne'
  have hJ : ContDiffAt ℝ ∞ J p := by unfold J; fun_prop
  fun_prop (disch := assumption)

structure Evaluation (n : ℕ) (P : Continuation.Bounds) (C K M : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound_nonneg : 0 ≤ M
  bound : ∀ p ∈ domain n P C, ‖evaluate p‖ ≤ M
  lipschitz : ∀ p ∈ domain n P C, ∀ q ∈ domain n P C,
    dist (evaluate p) (evaluate q) ≤ K * dist p q

theorem exists_evaluation (n : ℕ) (P : Continuation.Bounds) (C : ℝ) :
    ∃ K M, Evaluation n P C K M := by
  have hc := domain_compact n P C
  have hs (p) (hp : p ∈ domain n P C) : ContDiffAt ℝ 1 evaluate p :=
    (evaluate_smooth hp).of_le (by simp)
  have hl : LocallyLipschitzOn (domain n P C) evaluate := by
    intro x hx
    obtain ⟨K,s,hm,hk⟩ := (hs x hx).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := evaluate)
    (fun p hp => (hs p hp).continuousAt.continuousWithinAt)
  exact ⟨K,max 0 M,K.coe_nonneg,le_max_left _ _,
    fun p hp => (hM p hp).trans (le_max_right _ _),hK.dist_le_mul⟩


def chartInput (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (e : Basis n) (y : Directions n)
    (x : Fin n → ℝ) (H : Mat n) : Input n :=
  ((y.val,e y),(coords (radius W z t) (map e y x).val,‖point e y x‖),H)

theorem evaluate_chartInput (g : Geometry k φ P W z t) (e : Basis n) (y : Directions n)
    (x : Fin n → ℝ) (H : Mat n) :
    evaluate (chartInput W z t e y x H) = chartShape W z t e y x H := by
  have hn : Shape.normal (coords (radius W z t) (map e y x).val) =
      outer W z t (map e y x) := Shape.normal_at g.regular _ g.radii
  simp only [evaluate,chartInput,hn,chartShape]
  rfl

theorem chartInput_mem (he : Newton.Frame y.val (e y))
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (i : Fin n) (hτ : |τ| ≤ 1/4) (hH : ‖H‖ ≤ C) :
    chartInput W z t e y (τ • Continuation.direction i) H ∈ domain n P C := by
  have hh := point_dist he i τ
  rw [Real.dist_eq,abs_le] at hh
  refine ⟨⟨⟨y.prop,?_⟩,⟨(hj _).1,point_lower he _,?_⟩,?_⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => (he.norm_dir j).le
  · dsimp [chartInput]
    linarith only [hh.2,hτ]
  · simpa only [chartInput,mem_closedBall,dist_zero_right] using hH
  · exact (near_center he i τ).trans (by linarith only [hτ])

theorem chartInput_zero (he : Newton.Frame y.val (e y))
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (i : Fin n) (hH : ‖H‖ ≤ C) :
    chartInput W z t e y 0 H ∈ domain n P C := by
  simpa only [zero_smul] using chartInput_mem he hj i (τ := 0) (by norm_num) hH

def coordsBound (W : ℝ → Slice n) (z : Ambient n) (t L : ℝ) : Prop :=
  ∀ u v : Directions n, dist (coords (radius W z t) u.val) (coords (radius W z t) v.val) ≤
    L * dist u v

theorem chartInput_dist {L : ℝ} (he : Newton.Frame y.val (e y))
    (hl : 0 ≤ L) (hs : coordsBound W z t L) (i : Fin n) (τ : ℝ) (H : Mat n) :
    dist (chartInput W z t e y (τ • Continuation.direction i) H) (chartInput W z t e y 0 H) ≤
      max 1 (L * 2) * |τ| := by
  have hh : |τ| ≤ max 1 (L * 2) * |τ| :=
    le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _)
  have hz := (abs_nonneg _).trans hh
  dsimp only [chartInput]
  rw [Prod.dist_eq,dist_self,Prod.dist_eq,dist_self,Prod.dist_eq,point_zero,
    norm_eq_of_mem_sphere,map_zero]
  refine max_le hz (max_le (max_le ?_ ((point_dist he i τ).trans hh)) hz)
  exact (hs _ _).trans ((mul_le_mul_of_nonneg_left (near_center he i τ) hl).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)))

theorem Evaluation.remainder_bound {L : ℝ} (h : Evaluation n P C K M)
    (g : Geometry k φ P W z t) (he : Newton.Frame y.val (e y))
    (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (hl : 0 ≤ L) (hs : coordsBound W z t L) (i : Fin n) (ht : 0 < |τ|) (hτ : |τ| ≤ 1/4) :
    ‖remainder W z t e y i τ‖ ≤ K * max 1 (L * 2) := by
  have hh := chartHessian_bound g.regular he hj (τ • Continuation.direction i)
  have hb := (h.lipschitz _ (chartInput_mem he hj i hτ hh) _ (chartInput_zero he hj i hh)).trans
    (mul_le_mul_of_nonneg_left (chartInput_dist he hl hs i τ _) h.nonneg)
  rw [evaluate_chartInput g,evaluate_chartInput g,dist_eq_norm,← mul_assoc] at hb
  dsimp only [remainder]
  rw [norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ ht,mul_comm |τ|]
  exact hb

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
