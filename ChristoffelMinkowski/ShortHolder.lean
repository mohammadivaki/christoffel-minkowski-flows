module

public import ChristoffelMinkowski.ShortAngular
public import TauCeti.Analysis.PDE.Parabolic.Holder.Trace
public import TauCeti.Analysis.PDE.Parabolic.Holder.Interpolation.Basic
import Mathlib.Tactic.Linarith

/-!
# Hölder norms of the radial averages on a parabolic slab

Both the averaging radius and the bounds on the weight are independent
of the length of the time interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical TauCeti TauCeti.ParabolicSpaceTime

abbrev Cyl (X : Type*) (T : ℝ) := slab (E := X) 0 T

abbrev H (X : Type*) [MetricSpace X] (α : ℝ≥0) (T : ℝ) := HolderSpace α (Cyl X T) ℝ

abbrev Flat (n : ℕ) (α : ℝ≥0) (T : ℝ) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  HolderSpace α (Cyl (Ambient n) T) Y
abbrev Field (n : ℕ) (α : ℝ≥0) (T : ℝ) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  HolderSpace α (Cyl (Directions n) T) Y

abbrev Euclidean (n : ℕ) (α : ℝ≥0) (T : ℝ) := H (Ambient n) α T
abbrev Round (n : ℕ) (α : ℝ≥0) (T : ℝ) := H (Directions n) α T
abbrev Classical (n : ℕ) (α : ℝ≥0) {T : ℝ} (hT : 0 < T) :=
  ParabolicC2HolderSpace α (Ambient n) ℝ hT

variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {α : ℝ≥0} {T : ℝ} {n : ℕ}

theorem holder_of_bounds (hα : 0 < α) (f : X → Y) {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hb : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, dist (f x) (f y) ≤ D * dist x y ^ (α:ℝ)) :
    ∃ g : HolderSpace α X Y, (∀ x, g x = f x) ∧ ‖g‖ ≤ M + D := by
  have hf : HolderWith D.toNNReal α f := holderOnWith_univ.mp (HolderOnWith.of_dist_le
    fun x _ y _ => by simpa only [Real.coe_toNNReal _ hD] using hh x y)
  let b := BoundedContinuousFunction.ofNormedAddCommGroup f (hf.continuous hα) M hb
  let g : HolderSpace α X Y := HolderSpace.ofBoundedContinuousFunction b hf.memHolder
  have hg (x) : g x = f x := HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  exact ⟨g,hg,HolderSpace.norm_le_of_norm_le_of_norm_sub_le hM hD
    (fun x => (congrArg norm (hg x)).trans_le (hb x)) fun x y => by
      rw [hg,hg,← dist_eq_norm]; exact hh x y⟩

theorem hdist (f : HolderSpace α X Y) (x y : X) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y ^ (α:ℝ) := f.holderWith_nnnorm.dist_le _ _

theorem slab_dist (p q : Cyl X T) :
    dist p q = dist p.val.space q.val.space + √|p.val.time - q.val.time| :=
  ParabolicSpaceTime.dist_eq _ _

def ray (p : Cyl (Directions n) T) (r : ℝ) : Cyl (Ambient n) T :=
  slabMk (r • p.val.space.val) (slabTime p)

theorem ray_cont (p : Cyl (Directions n) T) : Continuous (ray p) := by
  have h : Continuous (fun r : ℝ => r • p.val.space.val) := continuous_id.smul continuous_const
  unfold ray
  simpa only [Function.comp_def,spatialSlice_apply] using!
    (spatialSlice (slabTime p)).continuous.comp h

theorem ray_dist (p q : Cyl (Directions n) T) {r : ℝ} (hr : r ∈ uIcc (1:ℝ) 2) :
    dist (ray p r) (ray q r) ≤ 2 * dist p q := by
  rw [uIcc_of_le (by norm_num)] at hr
  rw [slab_dist,slab_dist p q]
  simp only [ray,space_slabMk,time_slabMk,coe_slabTime]
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hr.1)]
  have he : dist p.val.space.val q.val.space.val = dist p.val.space q.val.space := rfl
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hr.2 (dist_nonneg (x := p.val.space)
    (y := q.val.space)),Real.sqrt_nonneg |p.val.time - q.val.time|]

def mean (χ : ℝ → ℝ) (f : Flat n α T Y) (p : Cyl (Directions n) T) :=
  ∫ r in (1:ℝ)..2, χ r • f (ray p r)

theorem mean_bound (hα : 0 < α) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {A : ℝ} (hA : 0 ≤ A) (ha : ∀ r ∈ uIcc (1:ℝ) 2, |χ r| ≤ A)
    (f : Flat n α T Y) :
    ∃ g : Field n α T Y, (∀ p, g p = mean χ f p) ∧ ‖g‖ ≤ (A + A * 2 ^ (α:ℝ)) * ‖f‖ := by
  rw [add_mul,mul_assoc A]
  have hi (p) : IntervalIntegrable (fun r => χ r • f (ray p r)) volume 1 2 :=
    (hχ.smul (f.continuous.comp (ray_cont p))).intervalIntegrable _ _
  apply holder_of_bounds hα (mean χ f) (by positivity) (by positivity)
  · intro p
    have hh (r) (hr : r ∈ uIoc (1:ℝ) 2) : ‖χ r • f (ray p r)‖ ≤ A * ‖f‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (ha _ (uIoc_subset_uIcc hr)) (f.norm_apply_le _) (norm_nonneg _) hA
    simpa [mean,show (2:ℝ) - 1 = 1 by norm_num] using intervalIntegral.norm_integral_le_of_norm_le_const hh
  · intro p q
    rw [dist_eq_norm,mean,mean,← intervalIntegral.integral_sub (hi p) (hi q)]
    have hh (r) (hr : r ∈ uIoc (1:ℝ) 2) :
        ‖χ r • f (ray p r) - χ r • f (ray q r)‖ ≤
        A * (2 ^ (α:ℝ) * ‖f‖) * dist p q ^ (α:ℝ) := by
      rw [← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm]
      have h := Real.rpow_le_rpow dist_nonneg (ray_dist p q (uIoc_subset_uIcc hr)) α.2
      rw [Real.mul_rpow (by norm_num) dist_nonneg] at h
      refine (mul_le_mul (ha _ (uIoc_subset_uIcc hr)) ((hdist f _ _).trans
        (mul_le_mul_of_nonneg_left h (norm_nonneg _))) dist_nonneg hA).trans_eq ?_
      ring!
    simpa [show (2:ℝ) - 1 = 1 by norm_num] using intervalIntegral.norm_integral_le_of_norm_le_const hh


theorem holder_operator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℝ} (hK : 0 ≤ K) (f : E → X → Y)
    (hb : ∀ z, ∃ g : HolderSpace α X Y, (∀ x, g x = f z x) ∧ ‖g‖ ≤ K * ‖z‖)
    (ha : ∀ u v x, f (u + v) x = f u x + f v x)
    (hs : ∀ (c : ℝ) u x, f (c • u) x = c • f u x) :
    ∃ L : E →L[ℝ] HolderSpace α X Y, ‖L‖ ≤ K ∧ ∀ z x, L z x = f z x := by
  choose g hg hn using hb
  let l : E →ₗ[ℝ] HolderSpace α X Y :=
    { toFun := g
      map_add' := fun u v => HolderSpace.ext fun x => by
        rw [HolderSpace.add_apply, hg, hg, hg, ha]
      map_smul' := fun c u => HolderSpace.ext fun x => by
        rw [RingHom.id_apply, HolderSpace.smul_apply, hg, hg, hs] }
  exact ⟨l.mkContinuous K hn,l.mkContinuous_norm_le hK hn,hg⟩

theorem mean_operator (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) (hα : 0 < α) (χ : ℝ → ℝ) (hχ : Continuous χ) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∃ L : Flat n α T Y →L[ℝ] Field n α T Y,
      ‖L‖ ≤ K ∧ ∀ f p, L f p = mean χ f p := by
  obtain ⟨A,hA⟩ := (isCompact_uIcc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hχ.continuousOn
  have ha (r) (hr : r ∈ uIcc (1:ℝ) 2) : |χ r| ≤ max A 1 :=
    (Real.norm_eq_abs _).symm.trans_le ((hA _ hr).trans (le_max_left _ _))
  have hpos : 0 < max A 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨max A 1 + max A 1 * 2 ^ (α:ℝ),by positivity,fun T =>
    holder_operator (by positivity) (mean χ) (mean_bound hα hχ hpos.le ha) ?_ ?_⟩
  · intro f g p
    have hi (u : Flat n α T Y) : IntervalIntegrable (fun r => χ r • u (ray p r)) volume 1 2 :=
      (hχ.smul (u.continuous.comp (ray_cont p))).intervalIntegrable _ _
    simp only [mean,HolderSpace.add_apply,smul_add,intervalIntegral.integral_add (hi f) (hi g)]
  · intro c f p
    simp only [mean,HolderSpace.smul_apply]
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun _ _ => smul_comm _ _ _

end ChristoffelMinkowski.Short

