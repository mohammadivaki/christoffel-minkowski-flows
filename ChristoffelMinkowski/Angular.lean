module

public import ChristoffelMinkowski.UniformRegularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The angular change of variables from the support Hessian

At a point of the radial graph, differentiate the supporting inequality
along a great circle of normals and a curve on the graph. The second
derivative test controls the derivative of the normal in terms of the
largest principal radius. This suffices for the uniform inverse estimates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation
open Spherical Homotopy

namespace RadialSlice
variable {n : ℕ} {P : Bounds} {B : ℕ → ℝ} {Z : Slice n}
    (R : RadialSlice Z P B)

theorem positive (u : Directions n) : 0 < R.ρ u.val :=
  (mul_pos zero_lt_two P.radius_pos).trans_le (R.bounds u).1

def ray (u : Directions n) (v : Ambient n) (s : ℝ) := u.val + s • v

def curve (u : Directions n) (v : Ambient n) (s : ℝ) := directionOf (ray u v s)

def tangent (u : Directions n) (v : Ambient n) := v - ⟪u.val, v⟫ • u.val

variable (u : Directions n) (v : Ambient n)

@[simp] theorem ray_zero : ray u v 0 = u.val := by simp [ray]

@[simp] theorem curve_zero : curve u v 0 = u := by
  apply Subtype.ext
  rw [curve, ray_zero, directionOf_val (tube_sphere n u.prop)]
  simp [unit]

theorem ray_deriv : HasDerivAt (ray u v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u.val

theorem norm_ray_deriv :
    HasDerivAt (fun s => ‖ray u v s‖) ⟪u.val,v⟫ 0 := by
  have hn : ray u v 0 ≠ 0 := by rw [ray_zero]; exact tube_ne (tube_sphere n u.prop)
  have hd := ((contDiffAt_norm ℝ (n := ∞) hn).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt 0 (ray_deriv u v)
  have he := (hd.pow 2).unique (ray_deriv u v).norm_sq
  apply hd.congr_deriv
  simp only [Function.comp_apply, ray_zero, norm_eq_of_mem_sphere, one_pow, mul_one,
    Nat.cast_ofNat] at he ⊢
  linarith only [he]

theorem curve_smooth : ContDiffAt ℝ ∞ (fun s => (curve u v s).val) 0 := by
  have hr : ContDiffAt ℝ ∞ (ray u v) 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hn : ray u v 0 ∈ tube n := by rw [ray_zero]; exact tube_sphere n u.prop
  apply ((unit_smooth (tube_ne hn)).comp 0 hr).congr_of_eventuallyEq
  filter_upwards [hr.continuousAt.eventually ((tube_open n).mem_nhds hn)] with t ht
  exact directionOf_val ht

theorem curve_deriv : HasDerivAt (fun s => (curve u v s).val) (tangent u v) 0 := by
  have hn : ray u v 0 ∈ tube n := by rw [ray_zero]; exact tube_sphere n u.prop
  have h := ((norm_ray_deriv u v).inv (norm_ne_zero_iff.mpr (tube_ne hn))).smul (ray_deriv u v)
  have he : (fun s => (curve u v s).val) =ᶠ[𝓝 (0 : ℝ)] unit ∘ ray u v := by
    filter_upwards [(ray_deriv u v).continuousAt.eventually ((tube_open n).mem_nhds hn)] with t ht
    exact directionOf_val ht
  apply (h.congr_of_eventuallyEq he).congr_deriv
  simp [tangent, sub_eq_add_neg]

def position (s : ℝ) := Z.X (R.label (curve u v s))

def normalAlong (s : ℝ) := (Z.ν (R.label (curve u v s))).val

def velocityAlong := R.ρ u.val • tangent u v +
    (fderiv ℝ R.ρ u.val (tangent u v)) • u.val

theorem position_smooth : ContDiffAt ℝ ∞ (R.position u v) 0 := by
  have hr := R.smooth (curve u v 0)
  rw [show R.position u v = fun s => R.z + R.ρ (curve u v s).val • (curve u v s).val from
    funext fun s => R.radial (curve u v s)]
  exact contDiffAt_const.add
    ((hr.comp 0 (curve_smooth u v)).smul (curve_smooth u v))

theorem position_deriv : HasDerivAt (R.position u v) (R.velocityAlong u v) 0 := by
  have hd := ((R.smooth (curve u v 0)).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt 0 (curve_deriv u v)
  have hh := (hd.smul (curve_deriv u v)).const_add R.z
  rw [show R.position u v = fun s => R.z + R.ρ (curve u v s).val • (curve u v s).val from
    funext fun s => R.radial (curve u v s)]
  apply hh.congr_deriv
  simp only [Function.comp_apply, curve_zero, velocityAlong]

theorem velocity_orthogonal (ho : Embedding.Outward Z.X Z.ν) :
    ⟪R.velocityAlong u v, (Z.ν (R.label u)).val⟫ = 0 := by
  let w := (Z.ν (R.label u)).val
  have hm : IsLocalMax (fun s => ⟪R.position u v s, w⟫) 0 :=
    Eventually.of_forall fun s => by
      simp only [position, curve_zero]
      exact ho.supporting (R.label u) _
  simpa using hm.hasDerivAt_eq_zero ((R.position_deriv u v).inner ℝ (hasDerivAt_const _ w))

theorem normal_formula (ho : Embedding.Outward Z.X Z.ν) :
    radialNormal R.ρ u.val = (Z.ν (R.label u)).val := by
  let ν := Z.ν (R.label u)
  have hpos : 0 < ⟪u.val, ν.val⟫ := by
    have h : ⟪Z.X (R.label ν), ν.val⟫ ≤ ⟪Z.X (R.label u), ν.val⟫ :=
      ho.supporting (R.label u) _
    rw [R.radial, R.radial, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      one_pow, mul_one, add_le_add_iff_left] at h
    exact pos_of_mul_pos_right ((R.positive ν).trans_le h) (R.positive u).le
  let j : FirstJet n := (u.val, R.ρ u.val, fderiv ℝ R.ρ u.val)
  let c := R.ρ u.val / ⟪u.val, ν.val⟫
  have hc : 0 < c := div_pos (R.positive u) hpos
  have he : normalVector j = c • ν.val := by
    apply ext_inner_right ℝ
    intro w
    have hv : ⟪R.velocityAlong u w, ν.val⟫ = 0 := R.velocity_orthogonal u w ho
    simp only [velocityAlong, tangent, inner_add_left, real_inner_smul_left, inner_sub_left,
      map_sub, map_smul, smul_eq_mul] at hv
    simp only [normalVector, j, c, inner_sub_left, real_inner_smul_left, toDual_symm_apply]
    rw [real_inner_comm ν.val w] at hv
    field_simp
    linarith only [hv]
  have hu : unit u.val = u.val := by simp [unit]
  unfold radialNormal
  rw [hu, norm_eq_of_mem_sphere, one_smul]
  change unit (normalVector j) = ν.val
  rw [he, unit, norm_smul, Real.norm_eq_abs, abs_of_pos hc, norm_eq_of_mem_sphere,
    mul_one, inv_smul_smul₀ hc.ne']

theorem contact_unique {X : C(Directions n, Ambient n)} {w : Directions n}
    {r : Fin n → ℝ} (hr : PrincipalRadii (Embedding.support X) w r)
    {x y : Directions n} (hx : Embedding.Contact X w x) (hy : Embedding.Contact X w y) :
    X x = X y := by
  have : Nonempty (Directions n) := ⟨x⟩
  have he (z : Directions n) (hz : Embedding.Contact X w z) :
      ⟪X z, w.val⟫ = Embedding.support X w := by
    refine ((Embedding.support_max X w).unique ⟨mem_range_self z, ?_⟩).symm
    rintro _ ⟨v, rfl⟩
    exact hz v
  by_contra hn
  let d := X x - X y
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let e : Directions n := ⟨‖d‖⁻¹ • d, by simp [norm_smul, hd.ne']⟩
  have ho : ⟪w.val,e.val⟫ = 0 := by
    change ⟪w.val, ‖d‖⁻¹ • (X x - X y)⟫ = 0
    rw [real_inner_smul_right, real_inner_comm, inner_sub_left, he x hx, he y hy,
      sub_self, mul_zero]
  obtain ⟨f, hf⟩ := hr.2
  obtain ⟨b, hb, _⟩ := hf e ho
  have hc : HasDerivAt (fun t => (circle w e ho t).val) e.val 0 := by
    simpa using! (((Real.hasDerivAt_cos 0).smul_const w.val).add
      ((Real.hasDerivAt_sin 0).smul_const e.val))
  have hg (z : Directions n) (hz : Embedding.Contact X w z) : ⟪X z, e.val⟫ = b 0 := by
    have hm : IsLocalMax (fun t =>
        ⟪X z, (circle w e ho t).val⟫ - Embedding.support X (circle w e ho t)) 0 := by
      apply Eventually.of_forall
      intro t
      dsimp only
      rw [show circle w e ho 0 = w by ext; simp [circle], he z hz, sub_self]
      exact sub_nonpos.mpr ((Embedding.support_max X _).2 (mem_range_self z))
    simpa [sub_eq_zero] using hm.hasDerivAt_eq_zero
      (((hasDerivAt_const (0:ℝ) (X z)).inner ℝ hc).sub hb.self_of_nhds)
  have he' : ⟪d,e.val⟫ = 0 := by unfold d; rw [inner_sub_left, hg x hx, hg y hy, sub_self]
  change ⟪d, ‖d‖⁻¹ • d⟫ = 0 at he'
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hd.ne'] at he'
  exact hd.ne' he'

theorem injective (ho : Embedding.Outward Z.X Z.ν)
    (hr : ∀ y, PrincipalRadii (Embedding.support Z.X) (Z.ν y) (fun i => (Z.κ y i)⁻¹)) :
    Function.Injective (Z.ν ∘ R.label) := by
  intro u w he
  have hy : Embedding.Contact Z.X (Z.ν (R.label u)) (R.label w) := by
    change Z.ν (R.label u) = Z.ν (R.label w) at he
    rw [he]
    exact ho.supporting _
  have hx := contact_unique (hr _) (ho.supporting (R.label u)) hy
  rw [R.radial, R.radial, add_right_inj] at hx
  have hnorm := congrArg norm hx
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (R.positive u), abs_of_pos (R.positive w), norm_eq_of_mem_sphere,
    norm_eq_of_mem_sphere, mul_one, mul_one] at hnorm
  rw [hnorm] at hx
  exact Subtype.ext (smul_right_injective _ (R.positive w).ne' hx)

theorem normal_deriv (ho : Embedding.Outward Z.X Z.ν) :
    ∃ b : Ambient n, HasDerivAt (R.normalAlong u v) b 0 ∧
      ⟪(Z.ν (R.label u)).val, b⟫ = 0 ∧
      ‖fderiv ℝ (radialNormal R.ρ) u.val v‖ ^ 2 = ⟪u.val, v⟫ ^ 2 + ‖b‖ ^ 2 := by
  have hs : ContDiffAt ℝ ∞ (radialNormal R.ρ) u.val :=
    (radialNormal_bounds (Z := fun _ : Unit => Z) (fun _ => R) 0).smooth () u.val u.prop
  have hcur := curve_deriv u v
  have h' : ContDiffAt ℝ ∞ (radialNormal R.ρ) (curve u v 0).val := by simpa
  have hd := (h'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hcur
  let b := fderiv ℝ (radialNormal R.ρ) (curve u v 0).val (tangent u v)
  have hdn : HasDerivAt (R.normalAlong u v) b 0 :=
    hd.congr_of_eventuallyEq (Eventually.of_forall fun s => (R.normal_formula _ ho).symm)
  have he : R.normalAlong u v 0 = (Z.ν (R.label u)).val := by simp [normalAlong]
  have hb : ⟪(Z.ν (R.label u)).val, b⟫ = 0 := by
    have h := hdn.norm_sq
    have hnorm : (fun r => ‖R.normalAlong u v r‖ ^ 2) = fun _ => 1 := by
      funext s
      simp [normalAlong]
    rw [hnorm, he] at h
    linarith only [h.unique (hasDerivAt_const _ _)]
  refine ⟨b, hdn, hb, ?_⟩
  have hmul := (norm_ray_deriv u v).smul hdn
  have heq : radialNormal R.ρ ∘ ray u v =ᶠ[𝓝 (0 : ℝ)]
      (fun r => ‖ray u v r‖) • R.normalAlong u v := by
    have hn : ray u v 0 ∈ tube n := by rw [ray_zero]; exact tube_sphere n u.prop
    filter_upwards [(ray_deriv u v).continuousAt.eventually ((tube_open n).mem_nhds hn)] with r hr
    have hc : (curve u v r).val = unit (ray u v r) := directionOf_val hr
    have hh : unit (curve u v r).val = (curve u v r).val := by simp [unit]
    change radialNormal R.ρ (ray u v r) = ‖ray u v r‖ • (Z.ν (R.label (curve u v r))).val
    rw [← R.normal_formula _ ho]
    unfold radialNormal
    rw [norm_eq_of_mem_sphere, one_smul, hh, hc]
  have hs' : ContDiffAt ℝ ∞ (radialNormal R.ρ) (ray u v 0) := by simpa
  have hx := ((hs'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    (ray_deriv u v)).unique (hmul.congr_of_eventuallyEq heq)
  rw [ray_zero, norm_eq_of_mem_sphere, one_smul, he] at hx
  rw [hx, norm_add_sq_real, real_inner_smul_right, real_inner_comm _ b, hb,
    norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
  ring

theorem velocity_bound :
    R.ρ u.val ^ 2 * (‖v‖ ^ 2 - ⟪u.val, v⟫ ^ 2) ≤ ‖R.velocityAlong u v‖ ^ 2 := by
  have hu : ⟪u.val, tangent u v⟫ = 0 := by
    simp [tangent, inner_sub_right, real_inner_smul_right]
  have hv : ‖tangent u v‖ ^ 2 = ‖v‖ ^ 2 - ⟪u.val,v⟫ ^ 2 := by
    rw [tangent, norm_sub_sq_real, real_inner_smul_right, real_inner_comm u.val v,
      norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  rw [velocityAlong, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm u.val, hu, mul_zero, mul_zero, mul_zero, add_zero, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, hv]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The derivative of the contact identity. -/
theorem contact_second {X N : ℝ → Ambient n} {a b : Ambient n}
    (hs : ContDiffAt ℝ ∞ X 0) (hx : HasDerivAt X a 0) (hn : HasDerivAt N b 0)
    (hmax : ∀ t r, ⟪X r, N t⟫ ≤ ⟪X t, N t⟫) :
    ∃ (V : ℝ → Ambient n) (A : Ambient n), V 0 = a ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt X (V t) t) ∧ HasDerivAt V A 0 ∧
      ⟪a,b⟫ + ⟪A,N 0⟫ = 0 := by
  let V := fun t => fderiv ℝ X t 1
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt X (V t) t := by
    have hu : ContDiffAt ℝ 1 X 0 := hs.of_le (by simp)
    filter_upwards [hu.eventually (by simp)] with r hr
    exact (hr.differentiableAt one_ne_zero).hasDerivAt
  have he := hv.self_of_nhds.unique hx
  have hd : ContDiffAt ℝ ∞ V 0 :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hdd := (hd.differentiableAt (by simp)).hasDerivAt
  refine ⟨V, _, he, hv, hdd, ?_⟩
  have hc : (fun r => (0 : ℝ)) =ᶠ[𝓝 0] fun r => ⟪V r,N r⟫ := by
    filter_upwards [hv] with r hr
    have hm : IsLocalMax (fun s => ⟪X s, N r⟫) r := Eventually.of_forall (hmax r)
    simpa using (hm.hasDerivAt_eq_zero (hr.inner ℝ (hasDerivAt_const _ (N r)))).symm
  have h := ((hdd.inner ℝ hn).congr_of_eventuallyEq hc).unique (hasDerivAt_const _ _)
  rwa [he] at h

/-- A great circle of normals moves with angular speed c. Differentiate
the difference between the support and the corresponding height of X. -/
theorem moving_contact {X N : ℝ → Ambient n} {a b : Ambient n}
    {s : Directions n → ℝ} {ν w : Directions n} {ho : ⟪ν.val,w.val⟫ = 0} {r : ℝ}
    (hs : ContDiffAt ℝ ∞ X 0) (hx : HasDerivAt X a 0) (hn : HasDerivAt N b 0)
    (hmax : ∀ t v, ⟪X v, N t⟫ ≤ ⟪X t, N t⟫)
    (hν : N 0 = ν.val) (he : ⟪X 0, ν.val⟫ = s ν)
    (hu : ∀ t, ∀ y : Directions n, ⟪X t, y.val⟫ ≤ s y)
    (hr : HasRadius ν w ho s r) (c : ℝ) :
    2 * c * ⟪a, w.val⟫ ≤ c^2 * r + ⟪a,b⟫ := by
  obtain ⟨V, A, hv, hV, hA, hcontact⟩ := contact_second hs hx hn hmax
  rw [hν] at hcontact
  obtain ⟨d, hd, hdd⟩ := hr
  let W := fun t => circle ν w ho (c*t)
  let Y := fun t => (W t).val
  let dY := fun t => c • ((-Real.sin (c*t)) • ν.val + Real.cos (c*t) • w.val)
  have hc (t : ℝ) : HasDerivAt (fun t => c*t) c t := by
    simpa using (hasDerivAt_id' t).const_mul c
  have hY (t : ℝ) : HasDerivAt Y (dY t) t :=
    (((Real.hasDerivAt_cos (c*t)).smul_const ν.val).add
      ((Real.hasDerivAt_sin (c*t)).smul_const w.val)).scomp t (hc t)
  have hW : W 0 = ν := by ext; simp [W, circle]
  have hY₀ : Y 0 = ν.val := by rw [show Y 0 = (W 0).val from rfl, hW]
  have hdY₀ : dY 0 = c • w.val := by simp [dY]
  have hdY : HasDerivAt dY ((-(c^2)) • ν.val) 0 := by
    have hh := ((((Real.hasDerivAt_sin (c*0)).neg.smul_const ν.val).add
      ((Real.hasDerivAt_cos (c*0)).smul_const w.val)).scomp 0 (hc 0)).const_smul c
    apply hh.congr_deriv
    simp [sq, smul_smul]
  have hds : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => s (W u)) (d (c*t)*c) t := by
    have ht : Tendsto (fun u => c*u) (𝓝 0) (𝓝 0) := by
      simpa using (hc 0).continuousAt.tendsto
    filter_upwards [ht.eventually hd] with t ht'
    exact ht'.comp t (hc t)
  have hds' : HasDerivAt (fun t => d (c*t)*c) ((r - s ν)*c*c) 0 :=
    (hdd.comp_of_eq 0 (hc 0) (by simp)).mul_const c
  have hm (t : ℝ) : s (W 0) - ⟪X 0, Y 0⟫ ≤ s (W t) - ⟪X t, Y t⟫ := by
    rw [hW, hY₀, he, sub_self]
    exact sub_nonneg.mpr (hu _ _)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun u => s (W u) - ⟪X u, Y u⟫)
      (d (c*t)*c - (⟪X t, dY t⟫ + ⟪V t, Y t⟫)) t := by
    filter_upwards [hds, hV] with t ht hv'
    exact ht.sub (hv'.inner ℝ (hY t))
  have h := WeakLimit.second_nonneg hm hf
    (hds'.sub ((hx.inner ℝ hdY).add (hA.inner ℝ (hY 0))))
  rw [hv, hY₀, hdY₀, real_inner_smul_right, real_inner_smul_right,
    he] at h
  linarith only [h, hcontact]

theorem normal_lower (ho : Embedding.Outward Z.X Z.ν)
    (hr : PrincipalRadii (Embedding.support Z.X) (Z.ν (R.label u))
      (fun i => (Z.κ (R.label u) i)⁻¹))
    {b : Ambient n} (hb : HasDerivAt (R.normalAlong u v) b 0)
    {c : ℝ} (hc : 0 < c) (hκ : ∀ i, c ≤ Z.κ (R.label u) i) :
    c * ‖R.velocityAlong u v‖ ≤ ‖b‖ := by
  let a := R.velocityAlong u v
  let ν := Z.ν (R.label u)
  have : Nonempty (Directions n) := ⟨u⟩
  by_cases ha : a = 0
  · change c * ‖a‖ ≤ _
    rw [ha, norm_zero, mul_zero]
    exact norm_nonneg _
  have hp := norm_pos_iff.mpr ha
  let w : Directions n := ⟨‖a‖⁻¹ • a, by simp [norm_smul, hp.ne']⟩
  have hw : ⟪ν.val,w.val⟫ = 0 := by
    change ⟪ν.val, ‖a‖⁻¹ • a⟫ = 0
    rw [real_inner_smul_right, real_inner_comm, R.velocity_orthogonal u v ho, mul_zero]
  have he : ⟪R.position u v 0, ν.val⟫ = Embedding.support Z.X ν := by
    simp only [position, curve_zero]
    refine ((Embedding.support_max Z.X ν).unique ⟨mem_range_self _, ?_⟩).symm
    rintro _ ⟨z, rfl⟩
    exact ho.supporting _ z
  obtain ⟨e, he'⟩ := hr.2
  let r := ∑ i, (Z.κ (R.label u) i)⁻¹ * ⟪e i, tangentVector ν w hw⟫ ^ 2
  have hr' : r ≤ c⁻¹ := by
    have hn : ‖tangentVector ν w hw‖ = 1 := norm_eq_of_mem_sphere w
    calc
      _ ≤ ∑ i, c⁻¹ * ⟪e i, tangentVector ν w hw⟫ ^ 2 := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (by
            simpa only [one_div] using one_div_le_one_div_of_le hc (hκ i)) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, e.sum_sq_inner_right, hn, one_pow, mul_one]
  have hh : 2 * (c * ‖a‖) * ⟪a,w.val⟫ ≤ (c * ‖a‖)^2 * r + ⟪a,b⟫ :=
    moving_contact (R.position_smooth u v) (R.position_deriv u v) hb
      (fun t s => ho.supporting _ _) (by simp [normalAlong, ν]) he
      (fun t z => (Embedding.support_max _ _).2 (mem_range_self _)) (he' w hw) _
  have hwa : ⟪a,w.val⟫ = ‖a‖ := by
    change ⟪a, ‖a‖⁻¹ • a⟫ = ‖a‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne']
  have hmul := mul_le_mul_of_nonneg_left hr' (sq_nonneg (c * ‖a‖))
  rw [show (c * ‖a‖)^2 * c⁻¹ = c * ‖a‖^2 by field_simp] at hmul
  rw [hwa] at hh
  change c * ‖a‖ ≤ ‖b‖
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh, hmul, real_inner_le_norm a b]

/-- For the scalar estimate it suffices to realize the squared norm in
a direction of least curvature. The coefficients below need not be the
components of the original velocity. -/
theorem differential_bound (ho : Embedding.Outward Z.X Z.ν)
    (hr : PrincipalRadii (Embedding.support Z.X) (Z.ν (R.label u))
      (fun i => (Z.κ (R.label u) i)⁻¹)) :
    ∃ b : Fin n → ℝ,
      R.ρ u.val ^ 2 * (‖v‖ ^ 2 - ⟪u.val, v⟫ ^ 2) ≤ ∑ j, b j ^ 2 ∧
      ‖fderiv ℝ (radialNormal R.ρ) u.val v‖ ^ 2 =
        ⟪u.val, v⟫ ^ 2 + ∑ j, (Z.κ (R.label u) j * b j) ^ 2 := by
  obtain ⟨d, hd, hdo, he⟩ := R.normal_deriv u v ho
  by_cases hi : Nonempty (Fin n)
  · obtain ⟨i, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := Z.κ (R.label u)) continuous_of_discreteTopology.continuousOn
    let c := Z.κ (R.label u) i
    have hc : 0 < c := inv_pos.mp (hr.1 i)
    have h := R.normal_lower u v ho hr hd hc (fun j => hmin (mem_univ j))
    refine ⟨Pi.single i (‖d‖ / c), ?_, ?_⟩
    · have hsum : (∑ j, (Pi.single i (‖d‖ / c) : Fin n → ℝ) j ^ 2) = (‖d‖ / c)^2 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      rw [hsum]
      exact (R.velocity_bound u v).trans
        (pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hc).mpr h) 2)
    · rw [he, Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]
        rw [show Z.κ (R.label u) i = c from rfl, mul_div_cancel₀ _ hc.ne']
      · intro j _ hj
        simp [hj]
      · simp
  · let : IsEmpty (Fin n) := not_nonempty_iff.mp hi
    obtain ⟨e, _⟩ := hr.2
    have hz (x : Ambient n) (hx : ⟪(Z.ν (R.label u)).val, x⟫ = 0) : ‖x‖^2 = 0 := by
      let w : Tangent (Z.ν (R.label u)) :=
        ⟨x, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
      change ‖w‖ ^ 2 = 0
      rw [← e.sum_sq_inner_right]
      exact Finset.sum_of_isEmpty _
    refine ⟨fun _ => 0, ?_, ?_⟩
    · rw [Finset.sum_of_isEmpty]
      exact (R.velocity_bound u v).trans_eq (hz _ (by
        rw [real_inner_comm]
        exact R.velocity_orthogonal u v ho))
    · rw [he, hz d hdo, Finset.sum_of_isEmpty]

end RadialSlice

theorem angular_of_solution {n k : ℕ} {φ : Ambient n → ℝ}
    {W : ℝ → Slice n} {t : ℝ} {P : Bounds} {B : ℕ → ℝ}
    (h : SolvesAt k φ W t) (R : RadialSlice (W t) P B) : Angular R :=
  ⟨fun u => R.normal_formula u h.outward, R.injective h.outward h.radii,
    fun u v => R.differential_bound u v h.outward (h.radii _)⟩

end ChristoffelMinkowski.Continuation
