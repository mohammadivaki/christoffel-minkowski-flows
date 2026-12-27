module

public import ChristoffelMinkowski.Supplement.Round
public import ChristoffelMinkowski.InitialSphere
public import ChristoffelMinkowski.LocalFlow
public import ChristoffelMinkowski.CenteredConvergence

/-!
# The stationary unit sphere and the dilation in (6.6)

Take n = 2, k = 1 and φ = 1. The inclusion of the unit sphere in Euclidean
three-space solves the normal motion (1.8) at every time. Its centroid is zero
and its support function is identically one. Its first elementary symmetric
polynomial is two. Thus the support function of the centered limit solves
(1.1) after the dilation by one half in Section 6.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.StationaryEmbedding

open Spherical Continuation Homotopy

def W (_ : ℝ) : Slice 2 where
  X := unitSphere 2
  D _ := 0
  ν := id
  κ _ _ := 1
  p := ⟨fun _ => 2, continuous_const⟩

theorem data : WeakLimit.StrictData (area 2) 1 (fun _ => 1) :=
  Round.Translations.strictData 2 1 zero_lt_one

theorem contact (t : ℝ) (u : Directions 2) : Embedding.Contact (W t).X u u :=
  InitialSphere.contact u

theorem support (t : ℝ) (u : Directions 2) : Embedding.support (W t).X u = 1 :=
  InitialSphere.support u

theorem tangent (u : Directions 2) (w : Ambient 2) (hw : ⟪u.val, w⟫ = 0) :
    ∃ c : ℝ → Directions 2, c 0 = u ∧ HasDerivAt (fun r => (c r).val) w 0 :=
  InitialSphere.tangent u w hw

theorem outward (t : ℝ) : Embedding.Outward (W t).X (W t).ν :=
  InitialSphere.outward 2

theorem principal (t : ℝ) (y : Directions 2) :
    PrincipalRadii (Embedding.support (W t).X) ((W t).ν y) (fun i => ((W t).κ y i)⁻¹) :=
  InitialSphere.principal y

theorem density (t : ℝ) : Prescribed 1 (Embedding.support (W t).X) (W t).p := by
  rw [funext (support t)]
  exact round_scale_example.1

theorem velocity_zero (t : ℝ) (y : Directions 2) :
    velocity 1 (fun _ => 1) (W t) y = 0 := by
  have h := Embedding.normal_velocity_eq (φ := fun _ => 1) (by decide : 1 ≤ 2)
    (density t) (principal t y)
  have he : speed (area 2) 1 (W t).p (fun _ => 1) ((W t).ν y) = 0 :=
    round_scale_example.2.1 _
  rw [he, zero_smul] at h
  exact h.symm

/-- The stationary embedding satisfies all the conditions in the definition
of a solution of (1.8), including the derivative of its position. -/
theorem solvesAt (t : ℝ) : SolvesAt 1 (fun _ => 1) W t where
  regular := {
    position := fun _ => (continuous_subtypeVal.comp continuous_snd).continuousAt
    velocity := fun _ => continuousAt_const
    derivative := Eventually.of_forall fun r y => hasDerivAt_const r y.val }
  outward := outward t
  radii := principal t
  density := density t
  motion := fun y => (velocity_zero t y).symm
  ordered := fun _ => monotone_const
  injective := Subtype.val_injective
  spacetime := ⟨fun _ => id, Eventually.of_forall fun _ _ => rfl, fun _ => contDiffAt_snd⟩
  smooth := ⟨id, fun _ => ⟨rfl, contDiffAt_id, by simp only [fderiv_id]; exact fun _ _ _ _ h => h⟩⟩

theorem body_eq (t : ℝ) :
    Approximation.body (Embedding.support (W t).X) = closedBall 0 1 := by
  rw [funext (support t)]
  have hs := Approximation.isSupport_of_radius (f := fun _ : Ambient 2 => (1 : ℝ))
    (fun _ => differentiableAt_const _) (fun _ => zero_lt_one)
    (fun _ _ _ => ⟨1, zero_le_one, radius_constant 1⟩)
  refine Subset.antisymm (hs.subset_ball zero_le_one (fun _ => le_rfl)) ?_
  intro x hx u
  exact (Round.support_ball zero_le_one u).2 ⟨x, hx, rfl⟩

theorem boundary (t : ℝ) :
    range (W t).X = frontier (Approximation.body (Embedding.support (W t).X)) := by
  rw [body_eq, frontier_closedBall _ one_ne_zero]
  exact Subtype.range_coe

theorem centroid_zero (t : ℝ) :
    centroid (Approximation.body (Embedding.support (W t).X)) = 0 := by
  rw [body_eq, centroid_eq_average]
  exact Round.Translations.centroid zero_lt_one _

def centeredSupport (t : ℝ) (u : Directions 2) : ℝ :=
  Embedding.support (W t).X u -
    ⟪centroid (Approximation.body (Embedding.support (W t).X)), u.val⟫

theorem centeredSupport_eq (t : ℝ) (u : Directions 2) : centeredSupport t u = 1 := by
  rw [centeredSupport, centroid_zero, inner_zero_left, sub_zero, support]

/-- Even pointwise convergence of the centered supports to a solution of
(1.1) for the original datum is impossible without dilation. -/
theorem no_unscaled_limit :
    ¬ ∃ s : Directions 2 → ℝ, (∀ u, Tendsto (fun t => centeredSupport t u) atTop (𝓝 (s u))) ∧
      Prescribed 1 s (fun _ => 1) := by
  rintro ⟨s, hs, hsol⟩
  have he : s = fun _ => 1 := by
    funext u
    exact tendsto_nhds_unique (hs u) (by simp_rw [centeredSupport_eq]; exact tendsto_const_nhds)
  rw [he] at hsol
  exact round_scale_example.2.2.1 hsol

/-- With the initial labels fixed, even pointwise convergence to a map
whose image solves (1.1) would force that map to be the unit inclusion. -/
theorem no_unscaled_label_limit :
    ¬ ∃ X : C(Directions 2, Ambient 2),
      (∀ y, Tendsto (fun t => (W t).X y - centroid (body (W t))) atTop (𝓝 (X y))) ∧
      Prescribed 1 (Embedding.support X) (fun _ => 1) := by
  rintro ⟨X, hx, hp⟩
  have he : X = (W 0).X := by
    ext1 y
    refine tendsto_nhds_unique (hx y) ?_
    have h (t) : centroid (body (W t)) = 0 := centroid_zero t
    simp_rw [h, sub_zero]
    exact tendsto_const_nhds
  rw [he, funext (support 0)] at hp
  exact round_scale_example.2.2.1 hp

/-- The assertion of uniqueness for the normal motion is incompatible
with an unscaled target for these data. No uniqueness theorem or local
existence hypothesis is needed to prove this incompatibility. -/
theorem unscaled_statement_false :
    ¬ ∃ V : ℝ → Slice 2, (V 0).X = unitSphere 2 ∧
      (∀ t, 0 ≤ t → SolvesAt 1 (fun _ => 1) V t) ∧
      (∀ U : ℝ → Slice 2, (U 0).X = unitSphere 2 →
        (∀ t, 0 ≤ t → SolvesAt 1 (fun _ => 1) U t) →
        ∀ t, 0 ≤ t → (V t).X = (U t).X) ∧
      ∃ X : C(Directions 2, Ambient 2),
        (∀ y, Tendsto (fun t => (V t).X y - centroid (body (V t))) atTop (𝓝 (X y))) ∧
        Prescribed 1 (Embedding.support X) (fun _ => 1) := by
  rintro ⟨V, _, _, hu, X, hx, hp⟩
  refine no_unscaled_label_limit ⟨X, ?_, hp⟩
  intro y
  refine (hx y).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [body, hu W rfl (fun r _ => solvesAt r) t ht]

theorem scale :
    pairing (area 2) (Embedding.support (W 0).X) (W 0).p /
      pairing (area 2) (fun _ => 1) (fun _ => 1) = 2 := by
  have he : ⇑(W 0).p = ⇑(Round.P 2 1 1) := by
    funext u
    change 2 = Round.P 2 1 1 u
    norm_num [Round.P_apply]
  rw [funext (support 0), he]
  exact (Round.scale_eq (by decide : 0 < 1) (by decide : 1 ≤ 2)
    zero_lt_one zero_lt_one).trans (by norm_num)

/-- The smooth convergence and both equations in the conclusion of Section 6
hold with γ = 2. The dilated sphere has radius 1/2. -/
theorem converges : Converges 1 (fun _ => 1) W := by
  let B := Round.Translations.ballSupport 2 1 zero_lt_one
  have hs : B.Strict := fun _ _ => zero_lt_one
  have hg (x : Ambient 2) : B.gauss x = x := by
    simp [B, WeakLimit.Support.gauss, WeakLimit.Support.sphericalGradient,
      Round.Translations.ballSupport]
  refine ⟨fun _ => B, B, fun t _ => ⟨hs, ?_⟩, hs, ?_, ?_, 2, by norm_num,
    scale.symm, ?_, ?_⟩
  · simp_rw [centroid_zero, sub_zero, hg]
    rfl
  · have h := centroid_zero 0
    rw [funext (support 0)] at h
    exact h
  · intro m
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      Eventually.of_forall fun _ _ _ => (dist_self _).trans_lt hε
  · simp only [mul_one]
    exact round_scale_example.1
  · change Prescribed 1 (fun _ : Directions 2 => (2 : ℝ) ^ (-(1 : ℝ) / ↑(1 : ℕ)) * 1)
      (fun _ => 1)
    norm_num [Real.rpow_neg_one, ← one_div]
    exact round_scale_example.2.2.2

private theorem support_of_gauss_range (B : WeakLimit.Support (Ambient 2) 2)
    (hs : B.Strict) (t : ℝ)
    (hr : range (fun y => (W t).X y -
      centroid (Approximation.body (Embedding.support (W t).X))) =
      range (fun u : Directions 2 => B.gauss u.val)) (u : Directions 2) :
    B.s u.val = centeredSupport t u := by
  have : Nonempty (Directions 2) := directions_nonempty _
  simp_rw [centroid_zero, sub_zero] at hr
  rw [centeredSupport_eq]
  have hi := Approximation.isSupport_of_radius
    (fun x => (B.smooth x).differentiableAt (by simp)) B.positive (by
      intro x y ho
      obtain ⟨r, hr', h⟩ := B.strict_hessian hs x y ho
      exact ⟨r, hr'.le, h⟩)
  apply le_antisymm
  · have hm : B.gauss u.val ∈ range (W t).X := hr.symm ▸
      (mem_range_self (f := fun x : Directions 2 => B.gauss x.val) u)
    obtain ⟨y, hy⟩ := hm
    rw [← B.gauss_normal u, ← hy]
    exact (contact t u y).trans_eq ((Embedding.contact_value (contact t u)).symm.trans
      (support t u))
  · have hm : (W t).X u ∈ range (fun x : Directions 2 => B.gauss x.val) :=
      hr ▸ (mem_range_self (f := (W t).X) u)
    obtain ⟨v, hv⟩ := hm
    dsimp only at hv
    have h := hi.inner_le (B.gauss_mem hi v) u
    rw [hv, ← Embedding.contact_value (contact t u), support] at h
    exact h

/-- The same obstruction applies to every choice of inverse Gauss maps in
the smooth convergence statement, already at order zero. -/
theorem no_unscaled_gauss_limit (B : ℝ → WeakLimit.Support (Ambient 2) 2)
    (D : WeakLimit.Support (Ambient 2) 2)
    (hr : ∀ t, 0 ≤ t → (B t).Strict ∧
      range (fun y => (W t).X y - centroid (Approximation.body (Embedding.support (W t).X))) =
        range (fun u : Directions 2 => (B t).gauss u.val))
    (hl : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ 0 (B t).gauss)
      (iteratedFDeriv ℝ 0 D.gauss) atTop (sphere (0 : Ambient 2) 1)) :
    ¬ Prescribed 1 (fun u : Directions 2 => D.s u.val) (fun _ => 1) := by
  intro h
  refine no_unscaled_limit ⟨_, fun u => ?_, h⟩
  have H := hl.tendsto_at u.prop
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at H
  have hg : Tendsto (fun t => (B t).gauss u.val) atTop (𝓝 (D.gauss u.val)) := by
    simpa only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using
      ((continuousMultilinearCurryFin0 ℝ (Ambient 2) (Ambient 2)).continuous.tendsto _).comp H
  have he := hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := u.val))
  simp only [WeakLimit.Support.gauss_normal] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact support_of_gauss_range _ (hr t ht).1 t (hr t ht).2 u

/-- A complete example for Theorem 1.1 with the unnormalized polynomial p₁.
The limit in (6.6) requires a dilation to solve (1.1). -/
theorem stationary_embedding_example :
    WeakLimit.StrictData (area 2) 1 (fun _ => 1) ∧
    (∀ t, SolvesAt 1 (fun _ => 1) W t) ∧
    (∀ t, centroid (Approximation.body (Embedding.support (W t).X)) = 0) ∧
    Converges 1 (fun _ => 1) W ∧
    ¬ ∃ s : Directions 2 → ℝ, (∀ u, Tendsto (fun t => centeredSupport t u) atTop (𝓝 (s u))) ∧
      Prescribed 1 s (fun _ => 1) :=
  ⟨data, solvesAt, centroid_zero, converges, no_unscaled_limit⟩

end ChristoffelMinkowski.StationaryEmbedding
