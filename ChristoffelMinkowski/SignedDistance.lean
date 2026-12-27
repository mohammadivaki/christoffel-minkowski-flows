module

public import ChristoffelMinkowski.DistanceTube
public import ChristoffelMinkowski.RadialChange
public import ChristoffelMinkowski.Admissible
public import ChristoffelMinkowski.LabelUniqueness
public import ChristoffelMinkowski.SupportLift

/-!
# Signed distance and the Weingarten map

Maximize the difference between the height of a point and the support
function. At a boundary point an interior tangent ball bounds this
difference by a negative multiple of the squared chord on the sphere.
Thus the maximum is nondegenerate. Its spatial gradient is the outward
normal. Differentiating along the inverse Gauss map identifies the
eigenvalues of the spatial differential.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t T : ℝ}

namespace Signed

def height (W : ℝ → Slice n) (p : ℝ × Ambient n) (v : Ambient n) :=
  ⟪p.2,v⟫ - extend (Embedding.support (W p.1).X) v

def d (W : ℝ → Slice n) (s : ℝ) (x : Ambient n) :=
  sSup ((fun v : Directions n => height W (s,x) v.val) '' univ)

def N (W : ℝ → Slice n) (s : ℝ) (x : Ambient n) :=
  (toDual ℝ (Ambient n)).symm (fderiv ℝ (d W s) x)

theorem at_surface (hw : SolvesAt k φ W t) (y : Directions n) :
    height W (t,(W t).X y) ((W t).ν y).val = 0 := by
  have : Nonempty (Directions n) := ⟨y⟩
  simp only [height, extend_dir, Embedding.contact_value (hw.outward.supporting y), sub_self]

theorem quadratic (hw : SolvesAt k φ W t) (y : Directions n) :
    ∃ b < 0, ∀ v : Directions n,
      height W (t,(W t).X y) v.val ≤ b * ‖v.val - ((W t).ν y).val‖^2 := by
  have : Nonempty (Directions n) := ⟨y⟩
  let s := Embedding.support (W t).X
  let u := (W t).ν y
  obtain ⟨x,hx⟩ := Space.lift _ (Continuation.smooth_support hw.density hw.injective hw.smooth)
  have hp : Prescribed k (Space.S n x) (W t).p := by rw [hx]; exact hw.density
  obtain ⟨R,hR,hr⟩ := Space.radius_near hp
  have he := hr.self_of_nhds
  rw [hx] at he
  let ρ := min R ((s u + s (-u))/2)
  have hρ : 0 < ρ := lt_min hR (half_pos (hw.outward.width u))
  have hr' (w) : ∃ r, PrincipalRadii s w r ∧ ∀ i, ρ ≤ r i := by
    obtain ⟨r,h,h'⟩ := he w
    exact ⟨r,h,fun i => (min_le_left _ _).trans (h' i)⟩
  have hw' : 2*ρ ≤ s u + s (-u) := by
    linarith [show ρ ≤ (s u + s (-u))/2 from min_le_right _ _]
  refine ⟨-ρ/2, by linarith, fun v => ?_⟩
  have h := Label.tangent_ball hr' hw'
    (fun w => (Embedding.support_max (W t).X w).2 (mem_range_self y))
    (Embedding.contact_value (hw.outward.supporting y)).symm v
  rw [inner_sub_left, real_inner_smul_left, real_inner_comm v.val u.val] at h
  simp only [height, extend_dir, norm_sub_sq_real, norm_eq_of_mem_sphere]
  change ⟪(W t).X y,v.val⟫ - s v ≤ -ρ / 2 * (1 ^ 2 - 2 * ⟪v.val,u.val⟫ + 1 ^ 2)
  linarith

theorem nondegenerate (hw : SolvesAt k φ W t) (y : Directions n) :
    SmoothMaximum.Nondegenerate (height W (t,(W t).X y)) ((W t).ν y) := by
  obtain ⟨b,hb,hq⟩ := quadratic hw y
  intro c hc hs w hd a ha ha'
  let F := fun r => (c r).val - ((W t).ν y).val
  have h₀ : F 0 = 0 := by simp [F, hc]
  have hF : ContDiffAt ℝ ∞ F 0 := hs.sub contDiffAt_const
  let V := fun t => fderiv ℝ F t 1
  have hV : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt F (V t) t := by
    have hu : ContDiffAt ℝ 1 F 0 := hF.of_le (by simp)
    filter_upwards [hu.eventually (by simp)] with r hr
    exact (hr.differentiableAt one_ne_zero).hasDerivAt
  have hv : V 0 = w := hV.self_of_nhds.unique (hd.sub_const _)
  have hv' : ContDiffAt ℝ ∞ V 0 :=
    (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let g := fun r => height W (t,(W t).X y) (c r).val
  have hg (r : ℝ) : b * ‖F 0‖^2 - g 0 ≤ b * ‖F r‖^2 - g r := by
    have hg₀ : g 0 = 0 := by simp only [g, hc, at_surface hw]
    rw [h₀, hg₀, norm_zero, sq, zero_mul, mul_zero, sub_zero]
    exact sub_nonneg.mpr (hq (c r))
  have h := WeakLimit.second_nonneg hg
    ((hV.and ha).mono fun _ he => (he.1.norm_sq.const_mul b).sub he.2)
    ((((hV.self_of_nhds.inner ℝ (hv'.differentiableAt (by simp)).hasDerivAt).const_mul 2).const_mul b).sub ha')
  simp only [hv,h₀,inner_zero_left,real_inner_self_eq_norm_sq,sub_zero] at h
  by_contra hn
  exact h.not_gt (mul_neg_of_neg_of_pos hb (by positivity))

theorem smooth (hw : SolvesAt k φ W t) (y : Directions n) :
    ContDiffAt ℝ ∞ (d W).uncurry (t,(W t).X y) := by
  apply SmoothMaximum.smooth (f := height W) _ _ (nondegenerate hw y)
  · intro v
    exact ((contDiffAt_snd.comp _ contDiffAt_fst).inner ℝ contDiffAt_snd).sub
      ((hw.smooth_support v).comp (f := fun p : (ℝ × Ambient n) × Ambient n => (p.1.1,p.2))
        ((t,(W t).X y),v.val) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))
  · intro v hv
    obtain ⟨b,hb,hq⟩ := quadratic hw y
    rw [at_surface hw]
    exact (hq v).trans_lt (mul_neg_of_neg_of_pos hb
      (pow_pos (norm_sub_pos_iff.mpr (mt Subtype.ext hv)) _))

theorem smooth_N (hw : SolvesAt k φ W t) (y : Directions n) :
    ContDiffAt ℝ ∞ (N W).uncurry (t,(W t).X y) :=
  (toDual ℝ (Ambient n)).symm.contDiff.contDiffAt.comp _
    (Newton.smooth_spatial_fderiv (g := d W) (smooth hw y))


theorem maximum (W : ℝ → Slice n) (t : ℝ) (x : Ambient n) :
    (∃ v : Directions n, d W t x = height W (t,x) v.val) ∧
    ∀ v : Directions n, height W (t,x) v.val ≤ d W t x := by
  have : Nonempty (Directions n) := directions_nonempty n
  have hc : Continuous (fun v : Directions n => height W (t,x) v.val) := by
    simp only [height, extend_dir]
    exact (continuous_const.inner continuous_subtypeVal).sub (Embedding.support _).continuous
  obtain ⟨v, _, h, h'⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty hc.continuousOn
  exact ⟨⟨v,h⟩, fun w => (h' w trivial).trans_eq h.symm⟩

theorem gradient (W : ℝ → Slice n) (t : ℝ) (x : Ambient n) :
    fderiv ℝ (d W t) x = innerSL ℝ (N W t x) := by
  ext w
  exact toDual_symm_apply.symm

theorem normal {x : Ambient n} {u : Directions n} (hd : DifferentiableAt ℝ (d W t) x)
    (hu : d W t x = height W (t,x) u.val) : N W t x = u.val := by
  let f := fun z => d W t z - height W (t,z) u.val
  have hm : IsLocalMin f x := by
    apply Eventually.of_forall
    intro z
    change d W t x - height W (t,x) u.val ≤ d W t z - height W (t,z) u.val
    rw [hu,sub_self]
    exact sub_nonneg.mpr ((maximum W t z).2 u)
  have he : HasFDerivAt (fun z => height W (t,z) u.val) (innerSL ℝ u.val) x := by
    simp only [height, real_inner_comm u.val]
    exact (innerSL ℝ u.val).hasFDerivAt.sub_const _
  have h := hm.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub he)
  rw [sub_eq_zero,gradient] at h
  exact (toDual ℝ (Ambient n)).injective h

theorem on_surface (hw : SolvesAt k φ W t) (y : Directions n) :
    d W t ((W t).X y) = 0 ∧ N W t ((W t).X y) = ((W t).ν y).val := by
  have hd : ContDiffAt ℝ ∞ (d W t) ((W t).X y) :=
    (smooth hw y).comp (f := fun z => (t,z)) ((W t).X y)
      (contDiffAt_const.prodMk contDiffAt_id)
  have he : d W t ((W t).X y) = 0 := by
    have := (maximum W t ((W t).X y)).2 ((W t).ν y)
    rw [at_surface hw] at this
    obtain ⟨v,hv⟩ := (maximum W t ((W t).X y)).1
    obtain ⟨b,hb,hq⟩ := quadratic hw y
    exact le_antisymm (hv.trans_le ((hq v).trans (mul_nonpos_of_nonpos_of_nonneg
      hb.le (sq_nonneg _)))) this
  exact ⟨he,normal (hd.differentiableAt (by simp)) (he.trans (at_surface hw y).symm)⟩

theorem zero_on_boundary (hw : SolvesAt k φ W t) {x : Ambient n} (hx : d W t x = 0) :
    ∃ z, (W t).X z = x := by
  change x ∈ range (W t).X
  rw [range_eq_frontier hw]
  let s := Embedding.support (W t).X
  change x ∈ frontier (Approximation.body s)
  refine ⟨subset_closure ?_, ?_⟩
  · intro v
    have h := (maximum W t x).2 v
    simp only [height,extend_dir,hx,sub_nonpos] at h
    exact h
  · intro hi
    obtain ⟨v,hv⟩ := (maximum W t x).1
    have h := (Approximation.mem_interior_iff s.continuous).mp hi v
    simp only [height,extend_dir,hx] at hv
    exact (sub_pos.mp h).ne (sub_eq_zero.mp hv.symm)

theorem distance (hw : SolvesAt k φ W t) (y : Directions n) :
    ∀ᶠ x in 𝓝 ((W t).X y),
      fderiv ℝ (d W t) x = innerSL ℝ (N W t x) ∧ DifferentiableAt ℝ (d W t) x ∧
      ⟪N W t x,N W t x⟫ = 1 ∧ (d W t x = 0 → ∃ z, (W t).X z = x) := by
  have hd : ContDiffAt ℝ 1 (d W t) ((W t).X y) :=
    ((smooth hw y).of_le (by simp)).comp (f := fun z => (t,z)) ((W t).X y)
      (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [hd.eventually (by simp)] with x hx
  have h := hx.differentiableAt one_ne_zero
  obtain ⟨v,hv⟩ := (maximum W t x).1
  refine ⟨gradient _ _ _, h, ?_, zero_on_boundary hw⟩
  rw [normal h hv,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]


theorem eigenframe (hw : SolvesAt k φ W t) (y : Directions n) :
    ∃ a : Fin n → Ambient n, (∀ i, ⟪N W t ((W t).X y), a i⟫ = 0) ∧
      (∀ i j, ⟪a i,a j⟫ = if i = j then 1 else 0) ∧
      ∀ i, fderiv ℝ (N W t) ((W t).X y) (a i) = (W t).κ y i • a i := by
  have : Nonempty (Directions n) := ⟨y⟩
  obtain ⟨z,hz⟩ := hw.interior
  obtain ⟨B,hb,hs,hg⟩ := Radial.translated_gauss (hw.radial hz) hw
  have he (v : Directions n) : N W t (B.gauss v.val + z) = v.val := by
    obtain ⟨a,ha⟩ := (Embedding.support_max (W t).X v).1
    have hu := hw.outward.unique v a fun b =>
      ((Embedding.support_max _ v).2 (mem_range_self b)).trans_eq ha.symm
    rw [← hu, (hg a).1, sub_add_cancel]
    exact (on_surface hw a).2
  let u := (W t).ν y
  have hp : PrincipalRadii (fun w : Directions n => B.s w.val) u (B.radii u) :=
    ⟨hb u, B.principal u⟩
  rw [funext hs] at hp
  obtain ⟨σ,hσ⟩ := ((hw.radii y).translate z).permutation hp
  let e := Newton.basis B u
  have ho (i) : ⟪u.val,(e i).val⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).property
  refine ⟨fun i => (e (σ i)).val, fun i => ?_, fun i j => ?_, fun i => ?_⟩
  · rw [(on_surface hw y).2]
    exact ho _
  · change ⟪e (σ i), e (σ j)⟫ = _
    simp only [e.inner_eq_ite, σ.apply_eq_iff_eq]
  · obtain ⟨c,hc,_,hd⟩ := SmoothMaximum.curve u _ (ho (σ i))
    have hg₀ : B.gauss u.val + z = (W t).X y := by rw [(hg y).1,sub_add_cancel]
    have hn : ContDiffAt ℝ ∞ (N W t) ((W t).X y) :=
      (smooth_N hw y).comp (f := fun z => (t,z)) ((W t).X y)
        (contDiffAt_const.prodMk contDiffAt_id)
    have hG := ((B.gauss_smooth (c 0)).differentiableAt (by simp)).hasFDerivAt
    have ha := (hG.comp_hasDerivAt 0 hd).add_const z
    have hN : DifferentiableAt ℝ (N W t) (B.gauss (c 0).val + z) := by
      rw [hc,hg₀]
      exact hn.differentiableAt (by simp)
    have hd' := hN.hasFDerivAt.comp_hasDerivAt 0 ha
    have hh := (hd'.congr_of_eventuallyEq (Eventually.of_forall fun r => (he (c r)).symm)).unique hd
    have h₁ : fderiv ℝ B.gauss u.val (e (σ i)).val = B.radii u (σ i) • (e (σ i)).val :=
      congrArg Subtype.val (B.dGauss_eigen u (σ i))
    rw [hc,hg₀,h₁, map_smul, ← hσ i] at hh
    have hκ : 0 < (W t).κ y i := inv_pos.mp ((hw.radii y).1 i)
    exact (inv_smul_eq_iff₀ hκ.ne').mp hh

end Signed

theorem distance_tube (hw : SolvesOn k φ W 0 T) (ht : t ∈ Ioo 0 T) (y : Directions n) :
    Nonempty (DistanceTube W t y) := by
  have h := hw _ (Ioo_subset_Ico_self ht)
  refine ⟨Signed.d W, Signed.N W, Signed.smooth_N h y, Signed.distance h y, ?_⟩
  filter_upwards [(continuous_fst.tendsto (t,y)).eventually (Ioo_mem_nhds ht.1 ht.2)]
    with p hp
  have h' := hw _ (Ioo_subset_Ico_self hp)
  exact ⟨(Signed.on_surface h' p.2).1,(Signed.on_surface h' p.2).2,Signed.eigenframe h' p.2⟩

end ChristoffelMinkowski.Spherical
