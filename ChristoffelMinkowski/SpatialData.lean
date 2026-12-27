module

public import ChristoffelMinkowski.FiniteSize
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating the geometric quantities in Section 5

Use the frame and the matrix speed of Section 3 on the actual solution.
The new geometric identities concern the time-dependent coordinate frame
and the geodesics through the point. The size estimates, curvature pinching
and multiplier bounds have already been obtained on the finite interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation Pinching Evolution

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {P : Continuation.Bounds}
    {W : ℝ → Slice n} {T t : ℝ} {y : Directions n}

/-- Bounds on the prescribed function alone. -/
structure AnisotropyBounds (k : ℕ) (φ : Ambient n → ℝ) (g h : ℝ) : Prop where
  gradient : ∀ u : Directions n, ‖fderiv ℝ (normalRoot k φ) u.val‖ ≤ g
  hessian : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) (r : ℝ),
    Homotopy.HasRadius u v ho (Approximation.root k φ) r → r ≤ h

theorem anisotropy_constants (hn : 0 < n) (hd : WeakLimit.StrictData (area n) k φ) :
    ∃ g h : ℝ, 0 ≤ g ∧ 0 ≤ h ∧ AnisotropyBounds k φ g h := by
  obtain ⟨_, h, _, hh, hQ⟩ := anisotropy_bounds hn hd
  have hc : Continuous (fun u : Directions n => fderiv ℝ (normalRoot k φ) u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((normalRoot_smooth hd u).continuousAt_fderiv (by simp)).comp
        (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨g, hg⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 0 g, h, le_max_left _ _, hh.le, fun u =>
    (hg u (mem_univ _)).trans (le_max_right _ _), fun u v ho r hr => (hQ u v ho r hr).2⟩

/-- The frame remains tangent in time. Along each geodesic its velocities
and the Weingarten equation hold in a neighborhood of the base point.
The mixed Weingarten matrix represents the speed also in the moving
coordinate frame, which need not remain orthonormal. -/
structure SpatialData (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) (T t : ℝ)
    (y : Directions n) where
  R : FiniteFrames k φ W T
  C : Coordinates k R.A t y (normalRoot k φ) (W t).X (fun z => ((W t).ν z).val)
  normal_differentiable : DifferentiableAt ℝ (fun s => ((W s).ν y).val) t
  tangent : ∀ᶠ s in 𝓝 t, ∀ i, ⟪((W s).ν y).val,C.G.e s i⟫ = 0
  spectrum : ∀ᶠ s in 𝓝 t, C.F (C.G.W s) = curvatureSpeed k ((W s).κ y)
  geodesic : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (fun s => (W t).X ((C.D i).c s)) (C.e i r i) r
  weingarten : ∀ i, ∀ᶠ r in 𝓝 (0 : ℝ),
    HasDerivAt (fun s => ((W t).ν ((C.D i).c s)).val) (normalField C.D C.e i i r) r

namespace SpatialData

variable (D : SpatialData k φ W T t y)

private theorem full (v : Ambient n) (hv : ⟪v,D.C.N.ν⟫ = 0) :
    v = ∑ i, ⟪v,D.C.N.e i⟫ • D.C.N.e i := by
  let u := (W t).ν y
  have hn : D.C.N.ν = u.val := D.C.normal.symm
  let e : Fin n → Tangent u := fun i =>
    ⟨D.C.N.e i, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [← hn]; exact D.C.N.tangent i)⟩
  let w : Tangent u := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    (by rw [← hn, real_inner_comm, hv])⟩
  have he : Orthonormal ℝ e := orthonormal_iff_ite.mpr D.C.N.orthogonal
  obtain ⟨b, _⟩ := (principal_constant u zero_lt_one).2
  have hc : Fintype.card (Fin n) = Module.finrank ℝ (Tangent u) :=
    (Module.finrank_eq_card_basis b.toBasis).symm
  have h := (OrthonormalBasis.mk he
    (he.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge).sum_repr' w
  simp only [OrthonormalBasis.coe_mk, real_inner_comm w (e _)] at h
  simpa only [e, w, Submodule.coe_sum, Submodule.coe_smul_of_tower] using!
    congrArg (fun z : Tangent u => z.val) h.symm

theorem normal_time : HasDerivAt (fun s => ((W s).ν y).val)
    (-(∑ m, D.C.N.gradSpeed m • D.C.N.e m)) t := by
  exact D.C.N.normal_time D.C.G.initial D.C.normal
    (D.tangent.mono fun s hs => ⟨by simp, hs⟩) D.full D.normal_differentiable D.C.G.velocity

theorem time : HasDerivAt (fun s => speedF k W s y)
    (∑ i, (D.R.A t y).dF i * D.C.G.dt i i) t := by
  have hd : HasDerivAt D.C.G.W D.C.G.dt t := by
    rw [hasDerivAt_pi]
    intro i
    rw [hasDerivAt_pi]
    exact D.C.G.differential i
  exact (D.C.S.time D.C.G.principal hd).congr_of_eventuallyEq (D.spectrum.mono fun _ hr => hr.symm)

def dU (i : Fin n) (r : ℝ) := fderiv ℝ D.C.F ((D.C.D i).W r) ((D.C.D i).U i r)

theorem speed_zero (i : Fin n) : D.dU i 0 = gradF (D.R.A t y) i := by
  rw [dU, (D.C.D i).principal, (D.C.D i).gradient, D.C.S.first.fderiv, D.C.S.diagonal]
  rfl

theorem speed_second (i : Fin n) : HasDerivAt (D.dU i) (secondSpeed D.C.F D.C.D i i) 0 := by
  have hd : HasFDerivAt (fderiv ℝ D.C.F) D.C.S.D₂ ((D.C.D i).W 0) := by
    rw [(D.C.D i).principal]
    exact D.C.S.second
  exact ((hd.comp_hasDerivAt 0 (D.C.spatial i)).clm_apply
    ((D.C.D i).hessian i)).differentiableAt.hasDerivAt

theorem speed_derivative (ht : t ∈ Ioo 0 T) (hk : 0 < k) (hkn : k ≤ n)
    (hp : ∀ i, 0 < (D.R.A t y).κ i) (i : Fin n) :
    ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt
      (fun s => speedF k W t ((D.C.D i).c s)) (D.dU i r) r := by
  have he (r) : speedF k W t ((D.C.D i).c r) = D.C.F ((D.C.D i).W r) := by
    rw [D.C.spectral _ _ ((D.C.D i).spectral r), speedF]
    exact congrArg (curvatureSpeed k) (funext (D.R.curvatures t (Ioo_subset_Ico_self ht) _)).symm
  have hs := D.C.speed.trans (D.C.diagonal _)
  have heul := euler_of_curvatureSpeed (D.R.A t y) hk hkn hp hs
    (speed_differential D.C.S D.C.diagonal hp)
  have hn : fderiv ℝ D.C.F ((D.C.D i).W 0) ≠ 0 := by
    rw [(D.C.D i).principal, D.C.S.first.fderiv]
    intro hD
    have hz := D.C.S.diagonal (h (D.R.A t y))
    simp only [hD, zero_apply, h, ite_true] at hz
    exact (curvatureSpeed_pos k hp).ne (hz.trans (heul.trans hs))
  have hc : ContinuousAt (fun r => fderiv ℝ D.C.F ((D.C.D i).W r)) 0 := by
    refine ContinuousAt.comp (f := (D.C.D i).W) ?_ (D.C.spatial i).continuousAt
    rw [(D.C.D i).principal]
    exact D.C.S.second.continuousAt
  simp_rw [he]
  filter_upwards [(D.C.D i).differential, hc.eventually_ne hn] with r hr hne
  have hd : DifferentiableAt ℝ D.C.F ((D.C.D i).W r) :=
    by_contra fun hd => hne (fderiv_zero_of_not_differentiableAt hd)
  exact hd.hasFDerivAt.comp_hasDerivAt r hr

def dQ (z : Ambient n) (i : Fin n) (r : ℝ) :=
  ⟪D.C.e i r i, ((W t).ν ((D.C.D i).c r)).val⟫ +
  ⟪(W t).X ((D.C.D i).c r) - z, normalField D.C.D D.C.e i i r⟫

theorem height_derivative (z : Ambient n) (i : Fin n) :
    ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt
      (fun s => height W z t ((D.C.D i).c s)) (D.dQ z i r) r := by
  filter_upwards [D.geodesic i, D.weingarten i] with r hr hs
  exact ((hr.sub_const z).inner ℝ hs).congr_deriv (add_comm _ _)

theorem height_zero (z : Ambient n) (i : Fin n) :
    D.dQ z i 0 = (D.R.A t y).κ i * ⟪(W t).X y - z,D.C.N.e i⟫ := by
  have hn : ((W t).ν y).val = D.C.N.ν := D.C.normal
  rw [dQ, D.C.initial, (D.C.D i).center, D.C.normal_value, hn, D.C.N.support_gradient]

theorem height_second (z : Ambient n) (i : Fin n) :
    HasDerivAt (D.dQ z i) (D.C.N.supportHessian ((W t).X y - z) i i) 0 := by
  have hr := D.C.N.support_second (z := fun r => (W t).X ((D.C.D i).c r) - z)
    (ν := fun r => ((W t).ν ((D.C.D i).c r)).val) (e := fun r => D.C.e i r i)
    (v := normalField D.C.D D.C.e i i) i i (by rw [(D.C.D i).center]; exact D.C.normal)
    (by rw [D.C.initial]) (D.C.normal_value i i) ((D.C.tangent i).sub_const z)
    (D.C.gauss i i) (D.C.weingarten i) (D.C.normal_derivative i i)
  simpa only [(D.C.D i).center] using! hr

/-- The two derivatives of the speed must be evaluated along the same
curve as the two derivatives of the position in (6.2). -/
def Compatible (φ : Ambient n → ℝ) (p : PointData k P W t y) : Prop :=
  p.A.f = φ ((W t).ν y).val ^ (-(1 : ℝ) / k) ∧
  ∀ i, ∃ (c : ℝ → Directions n) (v : ℝ → Ambient n) (d : ℝ → ℝ), c 0 = y ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => (W t).X (c s)) (v r) r) ∧
    v 0 = p.N.e i ∧ HasDerivAt v ((-p.A.κ i) • p.N.ν) 0 ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => speedF k W t (c s)) (d r) r) ∧
    d 0 = gradF p.A i ∧ HasDerivAt d (p.B i i) 0

include D in
theorem compatible_point (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H)
    (h₀ : W 0 = Z) (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) :
    ∃ p : PointData k P W t y, Compatible φ p := by
  have : Nonempty (Directions n) := ⟨y⟩
  let j : LocalTime k φ Z := ⟨T, W, h₀, hw, t, Ioo_subset_Ico_self ht⟩
  let A := D.R.A t y
  let u := (W t).ν y
  have hw' := hw t (Ioo_subset_Ico_self ht)
  have hc : A.κ = (W t).κ y := funext (D.R.curvatures t (Ioo_subset_Ico_self ht) y)
  have hμ : A.μ = multiplier (area n) k (W t).p (fun v => φ v.val) :=
    D.R.multiplier_eq t (Ioo_subset_Ico_self ht) y
  have hp (i) : 0 < A.κ i := by rw [hc]; exact inv_pos.mp ((hw'.radii y).1 i)
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun w =>
      (hd.smooth w).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  have hm : 0 < A.μ := by
    rw [hμ]
    refine multiplier_pos (area n) k ⟨(W t).p.continuous, fun v => ?_⟩ hφ
    obtain ⟨r, hr, he⟩ := hw'.density v
    exact (pk_pos hkn hr.1).trans_eq he
  have hn : u.val = D.C.N.ν := D.C.normal
  have hf : A.f = φ u.val ^ (-(1 : ℝ) / k) := by
    rw [D.C.value, ← hn]
    simp [normalRoot]
  have hF : A.F = curvatureSpeed k A.κ := D.C.speed.trans (D.C.diagonal _)
  have hdir := D.speed_derivative ht hk hkn hp
  refine ⟨{
    A := A
    N := D.C.N
    C := D.C.C
    dt := D.C.G.dt
    B := secondSpeed D.C.F D.C.D
    b := secondAnisotropy (normalRoot k φ) (fun w => ((W t).ν w).val) D.C.D D.C.e
    positive := hp
    pinching := ?_
    speed := hF
    linearization := speed_differential D.C.S D.C.diagonal hp
    multiplier_nonneg := hm.le
    multiplier_bound := hμ.trans_le (hb.multiplier_bound j)
    anisotropy := ?_
    variation := D.C.variation
    hessian := D.C.anisotropy_hessian (normalRoot_smooth hd u)
    time := D.time
    value := ?_
    directions := fun i => ⟨(D.C.D i).c, D.dU i, (D.C.D i).center, hdir i, D.speed_zero i,
      D.speed_second i⟩
    curvatures := hc
    normal := hn
    position_time := ?_
    normal_time := D.normal_time
    f_nonneg := (hf.symm ▸ (Real.rpow_pos_of_pos (hd.positive u) (-(1 : ℝ) / k))).le
    anisotropy_nonneg := ?_
    grad_bound := ?_
    geodesic := ?_
    paired := fun z i => ⟨(D.C.D i).c, D.dU i, D.dQ z i, (D.C.D i).center, hdir i,
      D.height_derivative z i, D.speed_zero i, D.height_zero z i, D.speed_second i,
      D.height_second z i⟩ }, hf, ?_⟩
  · intro i
    rw [hc]
    exact hb.pinching j y i
  · intro i
    obtain ⟨v, ho, hr⟩ := D.R.derivative hd t ht y i
    exact ha.hessian u v ho _ hr
  · rw [hF, hc]
    rfl
  · have hh := hw'.regular.derivative.self_of_nhds y
    rw [hw'.motion] at hh
    rw [hf, hF, hc, hμ, ← hn]
    exact hh
  · intro i
    obtain ⟨v, ho, hr⟩ := D.R.derivative hd t ht y i
    obtain ⟨r, hpos, hr'⟩ := hd.strict u v ho
    exact (hpos.trans_eq (radius_unique hr' hr)).le
  · intro i
    have hu : ‖D.C.N.e i‖ = 1 := by
      have hh := D.C.N.orthogonal i i
      rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at hh
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rwa [one_pow])
    rw [Normal.grad, ← D.C.gradient, ← hn]
    simpa only [Real.norm_eq_abs, hu, mul_one] using
      (fderiv ℝ (normalRoot k φ) u.val).le_of_opNorm_le (ha.gradient u) (D.C.N.e i)
  · intro i
    refine ⟨(D.C.D i).c, fun r => D.C.e i r i, (D.C.D i).center, D.geodesic i,
      by simp only [D.C.initial], ?_⟩
    simpa only [h, ite_true] using D.C.gauss i i

  · intro i
    refine ⟨(D.C.D i).c, fun r => D.C.e i r i, D.dU i, (D.C.D i).center, D.geodesic i,
      by simp only [D.C.initial], ?_, hdir i, D.speed_zero i, D.speed_second i⟩
    simpa only [h,ite_true] using D.C.gauss i i

include D in
theorem point (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hb : SizeBounds k φ Z P) (ha : AnisotropyBounds k φ P.G P.H)
    (h₀ : W 0 = Z) (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) :
    Nonempty (PointData k P W t y) := by
  obtain ⟨p,_⟩ := D.compatible_point hk hkn hd hb ha h₀ hw ht
  exact ⟨p⟩

end SpatialData
end ChristoffelMinkowski.Spherical
