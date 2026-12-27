module

public import ChristoffelMinkowski.RadialShape
public import ChristoffelMinkowski.IntegralCoordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Dependence of the weight in Lemma 6.2 on the radial two-jet

The Newton transformations of the shape operator are smooth functions
of the radial two-jet wherever the direction has unit length and the
radius is positive. On a compact set of such jets their traces have a
common Lipschitz bound. No lower bound on any curvature is needed.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical Newton

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {P : Bounds} {I : Set ℝ} {C : ℝ}

namespace Shape

variable {j : SecondJet n} {V : SecondJet n → Ambient n}

theorem operator_smooth (hu : j.1.1 ∈ sphere (0 : Ambient n) 1) (hr : 0 < j.1.2.1)
    (hV : ContDiffAt ℝ ∞ V j) :
    ContDiffAt ℝ ∞ (fun x => operator x (V x)) j := by
  have hn := (normal_smooth (j := j.1) hu hr).comp (f := Prod.fst) j contDiffAt_fst
  have hp : ContDiffAt ℝ ∞ (fun x => project (normal x.1) (V x)) j :=
    hV.sub ((hn.inner ℝ hV).smul hn)
  have he : j.1.2.1 • j.1.1 ≠ 0 := smul_ne_zero hr.ne' (tube_ne (tube_sphere n hu))
  have hd : ContDiffAt ℝ ∞ (fun x : SecondJet n => fderiv ℝ unit (x.1.2.1 • x.1.1)) j :=
    ((unit_smooth he).fderiv_right (m := ∞) (by simp)).comp
      (f := fun x => x.1.2.1 • x.1.1) j (contDiffAt_fst.snd.fst.smul contDiffAt_fst.fst)
  have hd' := hd.clm_apply hp
  have hN := ((normal_smooth (j := j.1) hu hr).fderiv_right (m := ∞) (by simp)).comp
    (f := Prod.fst) j contDiffAt_fst
  exact hN.clm_apply (hd'.prodMk ((contDiffAt_fst.snd.snd.clm_apply hd').prodMk
    (contDiffAt_snd.clm_apply hd')))

theorem transformation_smooth (hu : j.1.1 ∈ sphere (0 : Ambient n) 1) (hr : 0 < j.1.2.1)
    (l : ℕ) (hV : ContDiffAt ℝ ∞ V j) :
    ContDiffAt ℝ ∞ (fun x => transformation x l (V x)) j := by
  have hn := (normal_smooth (j := j.1) hu hr).comp (f := Prod.fst) j contDiffAt_fst
  have hp (A : SecondJet n → Ambient n) (ha : ContDiffAt ℝ ∞ A j) :
      ContDiffAt ℝ ∞ (fun x => project (normal x.1) (A x)) j :=
    ha.sub ((hn.inner ℝ ha).smul hn)
  induction l generalizing V with
  | zero => exact hp _ hV
  | succ l ih =>
    have hY (m) : ContDiffAt ℝ ∞
        (fun x => transformation x l (operator x (axes n m))) j :=
      ih (operator_smooth hu hr contDiffAt_const)
    have hc : ContDiffAt ℝ ∞
        (fun x => ambientScalar l (fun w => transformation x l (operator x w))) j :=
      (ContDiffAt.sum fun m _ => (hY m).inner ℝ contDiffAt_const).div_const _
    exact (hc.smul (hp _ hV)).sub (ih (operator_smooth hu hr hV))

theorem symmetric_smooth (hu : j.1.1 ∈ sphere (0 : Ambient n) 1) (hr : 0 < j.1.2.1)
    (m : ℕ) : ContDiffAt ℝ ∞ (fun x => symmetric x m) j := by
  cases m with
  | zero => exact contDiffAt_const
  | succ l =>
    have hY (m) : ContDiffAt ℝ ∞
        (fun x => transformation x l (operator x (axes n m))) j :=
      transformation_smooth hu hr l (operator_smooth hu hr contDiffAt_const)
    exact (ContDiffAt.sum fun m _ => (hY m).inner ℝ contDiffAt_const).div_const _

def weight (k : ℕ) (j : SecondJet n) :=
  symmetric j (n-k) * (j.1.2.1 ^ n * ⟪j.1.1,normal j.1⟫⁻¹)

theorem weight_smooth (hu : j.1.1 ∈ sphere (0 : Ambient n) 1) (hr : 0 < j.1.2.1)
    (k : ℕ) : ContDiffAt ℝ ∞ (weight k) j := by
  have hn := (normal_smooth (j := j.1) hu hr).comp (f := Prod.fst) j contDiffAt_fst
  have he : ⟪j.1.1,normal j.1⟫ ≠ 0 := by
    have hu' : ‖j.1.1‖ = 1 := by simpa using hu
    have hm : ⟪normalVector j.1, j.1.1⟫ = j.1.2.1 := by
      simp [normalVector, inner_sub_left, real_inner_smul_left, hu']
    rw [real_inner_comm, normal, unit, real_inner_smul_left, hm]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (normalVector_ne hu hr))) hr.ne'
  exact (symmetric_smooth hu hr _).mul
    ((contDiffAt_fst.snd.fst.pow n).mul ((contDiffAt_fst.fst.inner ℝ hn).inv he))

def jetSet (n : ℕ) (P : Bounds) (C : ℝ) : Set (SecondJet n) :=
  ((sphere (0 : Ambient n) 1) ×ˢ (Icc (2 * P.δ) P.D ×ˢ closedBall 0 C)) ×ˢ closedBall 0 C

theorem weight_lipschitz (n k : ℕ) (P : Bounds) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ jetSet n P C, ∀ y ∈ jetSet n P C,
      dist (weight k x) (weight k y) ≤ B * dist x y := by
  have : ProperSpace (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) :=
    FiniteDimensional.proper ℝ (Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)
  have hc : IsCompact (jetSet n P C) :=
    ((isCompact_sphere _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))).prod
      (isCompact_closedBall _ _)
  have hl : LocallyLipschitzOn (jetSet n P C) (weight k) := by
    intro x hx
    have hs : ContDiffAt ℝ 1 (weight k) x :=
      (weight_smooth (j := x) hx.1.1 ((mul_pos zero_lt_two P.radius_pos).trans_le hx.1.2.1.1)
        k).of_le (by simp)
    obtain ⟨K,s,hm,hk⟩ := hs.exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hm, hk⟩
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := weight (n := n) k) (s := jetSet n P C) hc hl
  exact ⟨B, by positivity, LipschitzOnWith.dist_le_mul (f := weight (n := n) k)
    (s := jetSet n P C) (K := B) hB⟩

end Shape

private theorem dist_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f g : Ambient n → F) (x : Ambient n) :
    dist (iteratedFDeriv ℝ (m + 1) f x) (iteratedFDeriv ℝ (m + 1) g x) =
      dist (iteratedFDeriv ℝ m (fderiv ℝ f) x) (iteratedFDeriv ℝ m (fderiv ℝ g) x) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact (continuousMultilinearCurryRightEquiv' ℝ m (Ambient n) F).symm.isometry.dist_eq _ _

private theorem dist_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : Ambient n → F) (x : Ambient n) :
    dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) = dist (f x) (g x) := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]

theorem dist_dataAt (f g : Ambient n → ℝ) (u : Directions n) :
    dist (dataAt f u) (dataAt g u) ≤ dist (f u.val) (g u.val) +
      dist (iteratedFDeriv ℝ 1 f u.val) (iteratedFDeriv ℝ 1 g u.val) +
      dist (iteratedFDeriv ℝ 2 f u.val) (iteratedFDeriv ℝ 2 g u.val) := by
  rw [dist_succ 0, dist_zero, dist_succ 1, dist_succ 0, dist_zero]
  simp only [dataAt, Prod.dist_eq, dist_self, max_le_iff]
  refine ⟨⟨by positivity, ⟨?_, ?_⟩⟩, le_add_of_nonneg_left (by positivity)⟩
  · exact (le_add_of_nonneg_right dist_nonneg).trans (le_add_of_nonneg_right dist_nonneg)
  · exact (le_add_of_nonneg_left dist_nonneg).trans (le_add_of_nonneg_right dist_nonneg)

theorem weight_eq (h : ∀ t ∈ I, Regular W z t) (ht : t ∈ I)
    (hw : SolvesAt k φ W t) (hb : (graph h).radiiBound P.δ P.D) (u : Directions n) :
    (graph h).weight k t u = Shape.weight k (dataAt ((graph h).ρ t) u) := by
  change _ = Shape.weight k (dataAt (radius W z t) u)
  rw [Shape.weight, Shape.symmetric_at (h t ht) hw (hb t ht), Shape.normal_at (h t ht) u (hb t ht)]
  rfl

theorem dataAt_mem (h : ∀ t ∈ I, Regular W z t) (ht : t ∈ I)
    (hb : (graph h).radiiBound P.δ P.D) (hc : UniformJets (graph h) I 2 C)
    (u : Directions n) : dataAt ((graph h).ρ t) u ∈ Shape.jetSet n P C := by
  refine ⟨⟨u.prop, hb t ht u, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    simpa only [dataAt, Graph.jet, norm_iteratedFDeriv_one] using hc 1 (by decide) t ht u
  · rw [mem_closedBall, dist_zero_right (E := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)]
    have hh := hc 2 le_rfl t ht u
    rw [Graph.jet, ← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at hh
    exact hh

/-- An interior ball bounds the radius in every direction from below. -/
theorem Regular.radius_lower {a : ℝ} (h : Regular W z t) (hw : SolvesAt k φ W t) (ha : 0 ≤ a)
    (hz : closedBall z a ⊆ body (W t)) (u : Directions n) : a ≤ radius W z t u.val := by
  have hh := height_lower hw ha hz (label W z t u)
  rw [Continuation.height, h.radial, add_sub_cancel_left, real_inner_smul_left] at hh
  exact hh.trans (mul_le_of_le_one_right (h.positive u).le (by
    simpa using real_inner_le_norm u.val ((W t).ν (label W z t u)).val))

/-- A common Lipschitz bound for the weight in Lemma 6.2. The constant
is independent of the center, time interval and solution. -/
theorem weight_lipschitz (n k : ℕ) (P : Bounds) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n} {I : Set ℝ}
      (h : ∀ t ∈ I, Regular W z t), (∀ t ∈ I, SolvesAt k φ W t) →
      (∀ t ∈ I, ∀ u : Directions n, 2 * P.δ ≤ (graph h).ρ t u.val) →
      UniformJets (graph h) I 2 C →
      ∀ t ∈ I, ∀ r ∈ I, ∀ u, dist ((graph h).weight k t u) ((graph h).weight k r u) ≤
        B * (dist ((graph h).ρ t u.val) ((graph h).ρ r u.val) +
          dist ((graph h).jet 1 t u) ((graph h).jet 1 r u) +
          dist ((graph h).jet 2 t u) ((graph h).jet 2 r u)) := by
  let Q : Bounds := { P with
    D := max P.D C
    diameter_pos := P.diameter_pos.trans_le (le_max_left _ _) }
  obtain ⟨B,hB,hl⟩ := Shape.weight_lipschitz n k Q C
  refine ⟨B,hB,?_⟩
  intro W φ z I h hw hlow hc t ht r hr u
  have hb : (graph h).radiiBound Q.δ Q.D := by
    intro s hs y
    have hh := hc 0 (by decide) s hs y
    rw [Graph.jet, norm_iteratedFDeriv_zero] at hh
    exact ⟨hlow s hs y, (le_abs_self _).trans (hh.trans (le_max_right _ _))⟩
  rw [weight_eq h ht (hw t ht) hb, weight_eq h hr (hw r hr) hb]
  exact (hl _ (dataAt_mem h ht hb hc u) _ (dataAt_mem h hr hb hc u)).trans
    (mul_le_mul_of_nonneg_left (dist_dataAt _ _ _) hB)

end ChristoffelMinkowski.Continuation.Radial
