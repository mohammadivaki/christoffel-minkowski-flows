module

public import ChristoffelMinkowski.RadialGauss
public import ChristoffelMinkowski.SupportPath
public import Mathlib.Analysis.Convex.Integral

/-!
# Uniform estimates after translation by the centroid

On the annulus 1/2 < ‖w‖ < 2 we use the inverse angular map to write the
homogeneous support function as the inner product of w and a point of
the radial graph. The inverse function theorem applies separately at each
direction. The estimates for the derivatives are uniform in time because
the first derivatives of the normal maps remain in a compact set of
invertible maps.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {ι : Type*} {n k : ℕ} {P : Bounds} {B : ℕ → ℝ} {Z : ι → Slice n}

def directionOf (w : Ambient n) : Directions n :=
  if h : w = 0 then (directions_nonempty n).some else ⟨unit w, unit_mem h⟩

theorem directionOf_val {w : Ambient n} (hw : w ∈ tube n) :
    (directionOf w).val = unit w := by simp [directionOf, tube_ne hw]

theorem directionOf_cont {w : Ambient n} (hw : w ∈ tube n) :
    ContinuousAt directionOf w := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact (unit_smooth (tube_ne hw)).continuousAt.congr
    (eventually_of_mem ((tube_open n).mem_nhds hw) fun _ hx => (directionOf_val hx).symm)

theorem angular_coordinates {c : ℝ} (hc : 0 < c)
    (R : ∀ i, RadialSlice (Z i) P B) (h : ∀ i, Angular (R i))
    (ho : ∀ i, Embedding.Outward (Z i).X (Z i).ν)
    (hκ : ∀ i y j, c ≤ (Z i).κ y j) :
    ∃ q : ι → Ambient n → Directions n,
      (∀ i, ∀ w ∈ tube n, (Z i).ν ((R i).label (q i w)) = directionOf w) ∧
      ∀ m : ℕ, JetBound (tube n) (fun i w => (q i w).val) m := by
  have : Nonempty (Directions n) := directions_nonempty _
  let N := fun i => radialNormal (R i).ρ
  have hn := radialNormal_bounds R
  have hsurj (i : ι) : Function.Surjective ((Z i).ν ∘ (R i).label) := by
    intro u
    obtain ⟨y, hy⟩ := (Embedding.support_max (Z i).X u).1
    obtain ⟨x, rfl⟩ := (R i).onto y
    refine ⟨x, (ho i).unique u _ (fun z => ?_)⟩
    dsimp only at hy
    rw [hy]
    exact (Embedding.support_max _ _).2 (mem_range_self z)
  let e (i : ι) := Equiv.ofBijective ((Z i).ν ∘ (R i).label) ⟨(h i).injective, hsurj i⟩
  have hcont (i : ι) : Continuous (e i) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply IsInducing.subtypeVal.continuousAt_iff.mpr
    have hh := ((hn 0).smooth i _ u.prop).continuousAt
    exact (hh.comp (x := u) continuous_subtypeVal.continuousAt).congr
      (Eventually.of_forall (h i).normal)
  let b (i : ι) := (hcont i).homeoOfEquivCompactToT2
  let q := fun i w => (b i).symm (directionOf w)
  have he (i : ι) (w : Ambient n) : (Z i).ν ((R i).label (q i w)) = directionOf w :=
    (b i).apply_symm_apply _
  refine ⟨q, fun i w _ => he i w, ?_⟩
  let v := fun i w => (q i w).val
  have hv (i : ι) (w : Ambient n) (hw : w ∈ tube n) : N i (v i w) = unit w :=
    ((h i).normal (q i w)).trans ((congrArg Subtype.val (he i w)).trans (directionOf_val hw))
  obtain ⟨K, hK, hi, hd⟩ := compact_differentials hc R h hκ
  refine inverse_coordinates (q := v) (tube_open n) hn
    (tube_fixed (fun _ hx => unit_smooth hx)) ?_ (fun i x _ => (q i x).prop)
    ⟨1, fun x hx => (norm_eq_of_mem_sphere (⟨x,hx⟩ : Directions n)).le⟩
    (fun i w hw => hv i w hw) hK hi (fun i w _ => hd i (q i w))
  intro i w hw
  refine normal_inverse_smooth (N := N i) (tube_ne hw) ((hn 0).smooth i _ (q i w).prop)
    (hi _ (hd i (q i w))) ?_ (eventually_of_mem ((tube_open n).mem_nhds hw) (hv i))
  exact continuous_subtypeVal.continuousAt.comp
    ((b i).symm.continuous.continuousAt.comp (directionOf_cont hw))

theorem angular_support (R : ∀ i, RadialSlice (Z i) P B)
    {q : ι → Ambient n → Directions n}
    (hq : ∀ m : ℕ, JetBound (tube n) (fun i w => (q i w).val) m)
    {center : ι → Ambient n} (hc : ∀ i, ‖(R i).z - center i‖ ≤ P.D)
    {s : ι → Ambient n → ℝ}
    (he : ∀ i, ∀ w ∈ tube n, s i w = ⟪(Z i).X ((R i).label (q i w)) - center i, w⟫)
    (m : ℕ) : JetBound (tube n) s m := by
  have hr : JetBound (sphere (0 : Ambient n) 1) (fun i => (R i).ρ) m :=
    ⟨fun i x hx => (R i).smooth ⟨x, hx⟩,
      fun j _ => ⟨B j, fun i x hx => (R i).derivatives j ⟨x, hx⟩⟩⟩
  have hρ := hr.comp (hq m) (fun i w _ => (q i w).prop)
  have hx := (hρ.pair (hq m)).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ × Ambient n => p.1 • p.2) from contDiff_fst.smul contDiff_snd)
  have hz : JetBound (tube n) (fun i _ => (R i).z - center i) m := by
    refine ⟨fun _ _ _ => contDiffAt_const, fun j _ => ⟨P.D, fun i w _ => ?_⟩⟩
    by_cases hj : j = 0
    · subst j
      rw [norm_iteratedFDeriv_zero]
      exact hc i
    · rw [iteratedFDeriv_const_of_ne hj]
      simpa using P.diameter_pos.le
  have hid : JetBound (tube n) (fun _ : ι => id) m :=
    tube_fixed (fun _ _ => contDiffAt_id) _
  have hh := ((hz.add hx).pair hid).smooth_comp
    (show ContDiff ℝ ∞ (fun p : Ambient n × Ambient n => ⟪p.1, p.2⟫)
      from contDiff_fst.inner ℝ contDiff_snd)
  apply hh.congr (tube_open n)
  intro i w hw
  rw [he i w hw, (R i).radial, add_sub_right_comm]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {W₀ : Slice n}
    {A : SupportSpace E n k} {t : ℝ} {K : Set (Fin n → ℝ)}

/-- Both the radial center and the centroid are in the same body. -/
theorem center_bound (F : SupportPath A W) (ht : 0 ≤ t) (R : RadialSlice (W t) P B) :
    ‖R.z - centroid (A.J (F.x t))‖ ≤ P.D := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hs : ∀ u, A.S (F.x t) u - ⟪R.z, u.val⟫ ≤ P.D := by
    intro u
    rw [F.represented t ht]
    obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X u).1
    obtain ⟨v, rfl⟩ := R.onto y
    dsimp only at hy
    rw [← hy, ← inner_sub_left]
    have h := real_inner_le_norm ((W t).X (R.label v) - R.z) u.val
    rw [norm_eq_of_mem_sphere, mul_one, R.radial, add_sub_cancel_left, norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ((mul_pos zero_lt_two P.radius_pos).le.trans (R.bounds v).1)] at h
    rw [R.radial, add_sub_cancel_left]
    exact h.trans (R.bounds v).2
  have hsub : A.J (F.x t) ⊆ closedBall R.z P.D := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    exact mem_closedBall_zero_iff.mp
      (((F.original t ht).translate R.z).subset_ball P.diameter_pos.le hs (mem_image_of_mem _ hx))
  have hK : IsCompact (A.J (F.x t)) := Approximation.compact_body (A.S (F.x t)).continuous
  have hp := ((isOpen_interior.measure_pos volume (F.inside t ht)).trans_le
    (measure_mono interior_subset)).ne'
  have hmem : centroid (A.J (F.x t)) ∈ closedBall R.z P.D := by
    rw [centroid_eq_average]
    exact (convex_closedBall R.z P.D).set_average_mem isClosed_closedBall hp
      hK.measure_lt_top.ne ((ae_restrict_mem hK.measurableSet).mono fun _ hx => hsub hx)
      (continuousOn_id.integrableOn_compact hK)
  rw [norm_sub_rev]
  exact (dist_eq_norm _ _).symm.trans_le (mem_closedBall.mp hmem)

theorem support_formula (F : SupportPath A W) (ht : 0 ≤ t) (h : SolvesAt k φ W t) (w : Ambient n)
    (hw : w ∈ tube n) (y : Directions n) (hy : (W t).ν y = directionOf w) :
    extend (A.S (F.z t)) w = ⟪(W t).X y - centroid (A.J (F.x t)), w⟫ := by
  have : Nonempty (Directions n) := directions_nonempty _
  have he : Embedding.support (W t).X (directionOf w) = ⟪(W t).X y, (directionOf w).val⟫ := by
    rw [← hy]
    refine (Embedding.support_max _ _).unique ⟨mem_range_self y, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact h.outward.supporting y x
  have hne := tube_ne hw
  have he' : extend (A.S (F.z t)) w = ‖w‖ * A.S (F.z t) (directionOf w) := by
    simp [Spherical.extend, directionOf, unit, hne]
  rw [he', SupportPath.z, A.center_apply, F.represented t ht, he, ← inner_sub_left,
    directionOf_val hw, unit, real_inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hne)]

/-- A compact subset of the positive cone bounds all coordinates below
by the same positive constant. -/
theorem cone_lower (hn : 0 < n) (hK : IsCompact K) (hp : ∀ v ∈ K, ∀ i, 0 < v i)
    (hne : K.Nonempty) : ∃ c : ℝ, 0 < c ∧ ∀ v ∈ K, ∀ i, c ≤ v i := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose v hv hmin using fun i : Fin n =>
    hK.exists_isMinOn hne (continuous_apply i).continuousOn
  obtain ⟨i, _, hi⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (f := fun i => v i i) continuous_of_discreteTopology.continuousOn
  exact ⟨v i i, hp _ (hv i) i, fun w hw j => (hi (mem_univ j)).trans (hmin j hw)⟩

/-- Lemma 6.5 for the homogeneous extensions of the translated supports.
The two additional inputs are the uniform local estimates on cylinders
of fixed length and the first-order geometric data for the angular map. -/
theorem lemma_6_5 (hk : 0 < k) (hkn : k ≤ n) (H : Theory k φ W₀)
    (h₀ : W 0 = W₀) (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (F : SupportPath A W)
    (hK : IsCompact K) (hp : ∀ v ∈ K, ∀ i, 0 < v i)
    (hm : ∀ t, 0 ≤ t → ∀ y, (W t).κ y ∈ K)
    (hlocal : ∀ U : ℝ, 0 < U → (∀ t, 0 ≤ t → ∀ y, speedF k W t y ≤ U) →
      Nonempty (InteriorEstimates k φ H.P W U))
    (ha : ∀ t, 0 ≤ t → ∀ B : ℕ → ℝ, ∀ R : RadialSlice (W t) H.P B, Angular R) :
    ∃ (U : Set (Ambient n)) (M : ℕ → ℝ), IsOpen U ∧ sphere (0 : Ambient n) 1 ⊆ U ∧
      (∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (extend (A.S (F.z t))) U) ∧
      (∀ m t, 0 ≤ t → ∀ w ∈ U, ‖iteratedFDeriv ℝ m (extend (A.S (F.z t))) w‖ ≤ M m) := by
  obtain ⟨B, hB⟩ := radial_bounds hk hkn H h₀ hw hK hp hm hlocal
  let R (i : Ici (0 : ℝ)) := (hB i i.prop).some
  obtain ⟨c, hc, hlow⟩ := cone_lower (hk.trans_le hkn) hK hp
    ⟨_, hm 0 le_rfl (directions_nonempty n).some⟩
  obtain ⟨q, hq, hd⟩ := angular_coordinates (Z := fun i : Ici (0 : ℝ) => W i) hc R
    (fun i => ha i i.prop B (R i)) (fun i => (hw i i.prop).outward)
    (fun i y => hlow _ (hm i i.prop y))
  have hj (m : ℕ) : JetBound (tube n)
      (fun i : Ici (0 : ℝ) => extend (A.S (F.z i))) m :=
    angular_support (Z := fun i : Ici (0 : ℝ) => W i) R hd
      (center := fun i => centroid (A.J (F.x i))) (fun i => center_bound F i.prop (R i))
      (fun i w hw' => support_formula F i.prop (hw i i.prop) w hw' _ (hq i w hw')) m
  choose M hM using fun m => (hj m).bound m le_rfl
  exact ⟨tube n, M, tube_open n, tube_sphere n,
    fun t ht w hw' => ((hj 0).smooth ⟨t, ht⟩ w hw').contDiffWithinAt,
    fun m t ht => hM m ⟨t, ht⟩⟩

end ChristoffelMinkowski.Continuation
