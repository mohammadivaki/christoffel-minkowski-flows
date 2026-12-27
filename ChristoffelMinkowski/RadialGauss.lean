module

public import ChristoffelMinkowski.UniformDerivatives
public import ChristoffelMinkowski.UniformWindows
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FunProp

/-!
# The angular change of variables

The radial normal is a smooth function of the direction, the radial
function and its first derivative when the radius is positive. We extend
the normal homogeneously with degree one. The radial part of its derivative
then has singular value one. The remaining singular values are estimated
by the principal curvatures and the lower bound on the radius.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {ι : Type*} {n : ℕ} {P : Bounds} {B : ℕ → ℝ} {Z : ι → Slice n}

def unit (w : Ambient n) := ‖w‖⁻¹ • w

theorem unit_mem {w : Ambient n} (hw : w ≠ 0) : unit w ∈ sphere (0 : Ambient n) 1 := by
  simp [unit, norm_smul, hw]

theorem unit_smooth {w : Ambient n} (hw : w ≠ 0) : ContDiffAt ℝ ∞ unit w :=
  ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.mpr hw)).smul contDiffAt_id

abbrev FirstJet (n : ℕ) := Ambient n × ℝ × (Ambient n →L[ℝ] ℝ)

def normalVector (j : FirstJet n) :=
  let v := (toDual ℝ (Ambient n)).symm j.2.2
  j.2.1 • j.1 - (v - ⟪v, j.1⟫ • j.1)

theorem normalVector_ne {j : FirstJet n} (hu : j.1 ∈ sphere (0 : Ambient n) 1)
    (hr : 0 < j.2.1) : normalVector j ≠ 0 := by
  have hn : ‖j.1‖ = 1 := by simpa using hu
  have he : ⟪normalVector j, j.1⟫ = j.2.1 := by
    simp [normalVector, inner_sub_left, real_inner_smul_left, hn]
  intro hz
  rw [hz, inner_zero_left] at he
  exact hr.ne he

theorem normalVector_smooth : ContDiff ℝ ∞ (normalVector (n := n)) := by
  let L : (Ambient n →L[ℝ] ℝ) →L[ℝ] Ambient n :=
    (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hv : ContDiff ℝ ∞ (fun j : FirstJet n => L j.2.2) :=
    L.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (contDiff_snd.fst.smul contDiff_fst).sub
    (hv.sub ((hv.inner ℝ contDiff_fst).smul contDiff_fst))

def radialNormal (ρ : Ambient n → ℝ) (w : Ambient n) :=
  ‖w‖ • unit (normalVector (unit w, ρ (unit w), fderiv ℝ ρ (unit w)))

theorem radialNormal_bounds (R : ∀ i, RadialSlice (Z i) P B) (m : ℕ) :
    JetBound (sphere (0 : Ambient n) 1) (fun i => radialNormal (R i).ρ) m := by
  let S := sphere (0 : Ambient n) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hn (w : Ambient n) (hw : w ∈ S) : w ≠ 0 := by
    simpa [S] using (show ‖w‖ ≠ 0 by rw [norm_eq_of_mem_sphere (⟨w, hw⟩ : Directions n)]; simp)
  have hu : JetBound S (fun _ : ι => unit) m := JetBound.fixed hs Subset.rfl (fun x hx =>
    unit_smooth (hn x hx))
  have hr (m : ℕ) : JetBound S (fun i => (R i).ρ) m :=
    ⟨fun i x hx => (R i).smooth ⟨x, hx⟩,
      fun j _ => ⟨B j, fun i x hx => (R i).derivatives j ⟨x, hx⟩⟩⟩
  let K := S ×ˢ (Icc (2 * P.δ) P.D ×ˢ closedBall (0 : Ambient n →L[ℝ] ℝ) (B 1))
  have hK : IsCompact K := hs.prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hmap (i : ι) : MapsTo unit S S := fun x hx => unit_mem (hn x hx)
  have hj := hu.pair (((hr m).comp hu hmap).pair (((hr (m+1)).derivative).comp hu hmap))
  have hcomp := hj.compact_comp (w := unit ∘ normalVector) hK
    (fun i x hx => by
      let y : Directions n := ⟨unit x, hmap i hx⟩
      refine ⟨y.prop, (R i).bounds y, mem_closedBall_zero_iff.mpr ?_⟩
      simpa only [norm_iteratedFDeriv_one, Function.comp_apply] using (R i).derivatives 1 y)
    (fun j hj => (unit_smooth (normalVector_ne hj.1
      ((mul_pos zero_lt_two P.radius_pos).trans_le hj.2.1.1))).comp j
        normalVector_smooth.contDiffAt)
  have hnorm : JetBound S (fun _ : ι => fun x => ‖x‖) m :=
    JetBound.fixed hs Subset.rfl (fun x hx => contDiffAt_norm ℝ (hn x hx))
  exact (hnorm.pair hcomp).smooth_comp
    (show ContDiff ℝ ∞ (fun z : ℝ × Ambient n => z.1 • z.2) from contDiff_fst.smul contDiff_snd)

/-- The first equality identifies the outward unit normal. In the last
field the numbers b are the components of the derivative of the radial
parametrization in a principal frame. The inequality discards the squared
radial derivative, and the equality is the Weingarten formula. -/
structure Angular {X : Slice n} (R : RadialSlice X P B) : Prop where
  normal : ∀ u : Directions n, radialNormal R.ρ u.val = (X.ν (R.label u)).val
  injective : Function.Injective (X.ν ∘ R.label)
  differential : ∀ (u : Directions n) (v : Ambient n), ∃ b : Fin n → ℝ,
    R.ρ u.val ^ 2 * (‖v‖ ^ 2 - ⟪u.val, v⟫ ^ 2) ≤ ∑ j, b j ^ 2 ∧
    ‖fderiv ℝ (radialNormal R.ρ) u.val v‖ ^ 2 =
      ⟪u.val, v⟫ ^ 2 + ∑ j, (X.κ (R.label u) j * b j) ^ 2

theorem Angular.lower {X : Slice n} {R : RadialSlice X P B} (h : Angular R)
    {c : ℝ} (hc : 0 < c) (hκ : ∀ y i, c ≤ X.κ y i)
    (u : Directions n) (v : Ambient n) :
    min 1 (c * (2 * P.δ)) * ‖v‖ ≤ ‖fderiv ℝ (radialNormal R.ρ) u.val v‖ := by
  obtain ⟨b, hb, he⟩ := h.differential u v
  let m := min 1 (c * (2 * P.δ))
  have hm : 0 < m := lt_min zero_lt_one (mul_pos hc (mul_pos zero_lt_two P.radius_pos))
  have h₁ : m ≤ 1 := min_le_left _ _
  have h₂ : m ≤ c * R.ρ u.val :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (R.bounds u).1 hc.le)
  have h₃ : 0 ≤ ‖v‖ ^ 2 - ⟪u.val, v⟫ ^ 2 := by
    have h' := abs_real_inner_le_norm u.val v
    rw [norm_eq_of_mem_sphere, one_mul] at h'
    exact sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h' 2)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he, mul_pow]
  calc
    _ = m^2 * ⟪u.val, v⟫^2 + m^2 * (‖v‖ ^ 2 - ⟪u.val, v⟫ ^ 2) := by unfold m; ring
    _ ≤ ⟪u.val, v⟫^2 + (c * R.ρ u.val)^2 * (‖v‖ ^ 2 - ⟪u.val, v⟫ ^ 2) :=
      add_le_add (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hm.le h₁))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le h₂ 2) h₃)
    _ ≤ _ := by
      apply add_le_add_right
      rw [mul_pow, mul_assoc]
      refine (mul_le_mul_of_nonneg_left hb (sq_nonneg c)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hκ _ i) 2) (sq_nonneg _)

theorem compact_differentials {c : ℝ} (hc : 0 < c)
    (R : ∀ i, RadialSlice (Z i) P B) (h : ∀ i, Angular (R i))
    (hκ : ∀ i y j, c ≤ (Z i).κ y j) :
    ∃ K : Set (Ambient n →L[ℝ] Ambient n), IsCompact K ∧
      (∀ L ∈ K, L.IsInvertible) ∧ ∀ i, ∀ u : Directions n,
        fderiv ℝ (radialNormal (R i).ρ) u.val ∈ K := by
  let d := min 1 (c * (2 * P.δ))
  have hd : 0 < d := lt_min zero_lt_one (mul_pos hc (mul_pos zero_lt_two P.radius_pos))
  obtain ⟨C, hC⟩ := (radialNormal_bounds R 1).bound 1 le_rfl
  let S := {L : Ambient n →L[ℝ] Ambient n | ∀ v, d * ‖v‖ ≤ ‖L v‖}
  have hs : IsClosed S := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_id.clm_apply continuous_const).norm
  refine ⟨closedBall 0 C ∩ S, (isCompact_closedBall _ _).inter_right hs, ?_, ?_⟩
  · intro L hL
    have hinj : Function.Injective L := by
      intro x y he
      have hh := hL.2 (x-y)
      rw [map_sub, he, sub_self, norm_zero] at hh
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hd))
    have hb : Function.Bijective L.toLinearMap :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap hb).toContinuousLinearEquiv, rfl⟩
  · intro i u
    exact ⟨mem_closedBall_zero_iff.mpr (by simpa only [norm_iteratedFDeriv_one] using hC i _ u.prop),
      (h i).lower hc (hκ i) u⟩

theorem normal_inverse_smooth {N q : Ambient n → Ambient n} {w : Ambient n}
    (hw : w ≠ 0) (hn : ContDiffAt ℝ ∞ N (q w))
    (hi : (fderiv ℝ N (q w)).IsInvertible) (hq : ContinuousAt q w)
    (he : N ∘ q =ᶠ[𝓝 w] unit) : ContDiffAt ℝ ∞ q w := by
  obtain ⟨L, hL⟩ := hi
  have hd : HasFDerivAt N (L : Ambient n →L[ℝ] Ambient n) (q w) := by
    rw [hL]
    exact (hn.differentiableAt (by simp)).hasFDerivAt
  have hinv := hn.to_localInverse hd (by simp)
  have hleft := (hn.hasStrictFDerivAt hd (by simp)).eventually_left_inverse
  rw [show N (q w) = unit w from he.eq_of_nhds] at hinv
  apply (hinv.comp w (unit_smooth hw)).congr_of_eventuallyEq
  filter_upwards [hq.eventually hleft, he] with v hv hv'
  rw [Function.comp_apply, ← hv']
  exact hv.symm

def tube (n : ℕ) := {w : Ambient n | ‖w‖ ∈ Ioo (1/2 : ℝ) 2}

theorem tube_open (n : ℕ) : IsOpen (tube n) := isOpen_Ioo.preimage continuous_norm

theorem tube_sphere (n : ℕ) : sphere (0 : Ambient n) 1 ⊆ tube n := by
  intro u hu
  have he : ‖u‖ = 1 := by simpa using hu
  norm_num [tube, he]

theorem tube_ne {w : Ambient n} (h : w ∈ tube n) : w ≠ 0 :=
  norm_ne_zero_iff.mp ((show (0:ℝ) < 1 / 2 by norm_num).trans h.1).ne'

theorem tube_fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Ambient n → F} (h : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ w x) (m : ℕ) :
    JetBound (tube n) (fun _ : ι => w) m := by
  have hK := (isCompact_closedBall (0 : Ambient n) 2).inter_right
    (isClosed_le (continuous_const (y := (1/2 : ℝ))) continuous_norm)
  apply JetBound.fixed hK
  · exact fun _ hx => ⟨mem_closedBall_zero_iff.mpr hx.2.le, hx.1.le⟩
  · exact fun x hx => h x (norm_ne_zero_iff.mp
      ((show (0:ℝ) < 1/2 by norm_num).trans_le hx.2).ne')

end ChristoffelMinkowski.Continuation
