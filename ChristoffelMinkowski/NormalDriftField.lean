module

public import ChristoffelMinkowski.NormalDriftContact
public import ChristoffelMinkowski.UniformDerivatives
import Mathlib.Topology.MetricSpace.Thickening
/-!
# The field governing the motion of the normals

We extend the differential of the inverse Gauss map by the identity on
the normal line. Its inverse maps minus the spherical gradient of the
speed to the velocity of the normal in the original parametrization.
Strict convexity of the limiting hypersurface gives a common compact set
on which the inverse depends smoothly on the point and the differential.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.NormalDrift

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ}
  {w : ℝ → Ambient n → ℝ} {B D : WeakLimit.Support (Ambient n) n}

open LabelFlow

abbrev Data (n : ℕ) := Ambient n × (Ambient n →L[ℝ] Ambient n)

def data (B : WeakLimit.Support (Ambient n) n) (x : Ambient n) : Data n :=
  (x, fderiv ℝ B.gauss x)

def form (p : Data n) : Ambient n →L[ℝ] Ambient n :=
  p.2.comp (ContinuousLinearMap.id ℝ _ - radial p.1) + radial p.1

theorem form_apply (p : Data n) (v : Ambient n) :
    form p v = p.2 (Newton.project p.1 v) + ⟪p.1,v⟫ • p.1 := rfl

theorem smooth_form (n : ℕ) : ContDiff ℝ ∞ (form (n := n)) := by
  have hr := (smooth_radial n).comp (contDiff_fst (F := Ambient n →L[ℝ] Ambient n))
  exact (contDiff_snd.clm_comp (contDiff_const.sub hr)).add hr

theorem invertible (hB : B.Strict) (u : Directions n) :
    (form (data B u.val)).IsInvertible := by
  have hinner (v : Ambient n) : ⟪u.val,form (data B u.val) v⟫ = ⟪u.val,v⟫ := by
    let w : Tangent u := ⟨Newton.project u.val v,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (Newton.project_normal (norm_eq_of_mem_sphere u) _)⟩
    have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B.derivative_tangent u w)
    rw [form_apply,data,inner_add_right,hw,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one,zero_add]
  have hker (v : Ambient n) (hv : form (data B u.val) v = 0) : v = 0 := by
    have hn : ⟪u.val,v⟫ = 0 := by rw [← hinner v,hv,inner_zero_right]
    simp only [form_apply,data,Newton.project,hn,zero_smul,sub_zero,add_zero] at hv
    let w : Tangent u := ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hn⟩
    have hw : B.dGauss u w = 0 := Subtype.ext hv
    exact congrArg Subtype.val ((B.dGauss_bijective hB u).1 (hw.trans (map_zero _).symm))
  let A := (form (data B u.val)).toLinearMap
  have hi : Function.Injective A := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hker)
  exact ⟨(LinearEquiv.ofBijective A ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
    ).toContinuousLinearEquiv, rfl⟩

def coefficient (p : Data n) : (Ambient n →L[ℝ] ℝ) →L[ℝ] Ambient n :=
  (form p).inverse.comp (-((ContinuousLinearMap.id ℝ _ - radial p.1).comp
    (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap))

def field (B : WeakLimit.Support (Ambient n) n) (f : Ambient n → ℝ) (x : Ambient n) :=
  coefficient (data B x) (fderiv ℝ f x)

theorem smooth_data (B : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    ContDiffAt ℝ ∞ (data B) u.val :=
  contDiffAt_id.prodMk ((B.gauss_smooth u).fderiv_right (by simp))

theorem smooth_coefficient {p : Data n} (hp : (form p).IsInvertible) :
    ContDiffAt ℝ ∞ coefficient p := by
  have hi : ContDiffAt ℝ ∞ (fun q : Data n => (form q).inverse) p :=
    hp.contDiffAt_map_inverse.comp p (smooth_form n).contDiffAt
  have hr := (smooth_radial n).contDiffAt.comp (f := Prod.fst) p contDiffAt_fst
  exact hi.clm_comp (((contDiffAt_const.sub hr).clm_comp contDiffAt_const).neg)

theorem smooth_field (hB : B.Strict) (u : Directions n) {f : Ambient n → ℝ}
    (hf : ContDiffAt ℝ ∞ f u.val) : ContDiffAt ℝ ∞ (field B f) u.val :=
  ((smooth_coefficient (invertible hB u)).comp _ (smooth_data B u)).clm_apply
    (hf.fderiv_right (by simp))

theorem field_smul (B : WeakLimit.Support (Ambient n) n) (f : Ambient n → ℝ) (a : ℝ) :
    field B (a • f) = fun x => a • field B f x := by
  funext x
  rw [field,fderiv_const_smul_field,Pi.smul_apply,map_smul]
  rfl

theorem equation {c : Ambient n} (hkn : k ≤ n)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (ht : 0 < t) (hB : B.Strict)
    (hr : range (fun y => (W t).X y - c) = range (fun u : Directions n => B.gauss u.val))
    {f : Ambient n → ℝ} (hf : ∀ u : Directions n, ContDiffAt ℝ ∞ f u.val)
    (he : ∀ u : Directions n, f u.val = speed (area n) k (W t).p (fun v => φ v.val) u)
    (y : Directions n) : HasDerivAt (fun r => ((W r).ν y).val) (field B f ((W t).ν y).val) t := by
  obtain ⟨v,hv,ho⟩ := normal_derivative hw ht y
  apply hv.congr_deriv
  symm
  apply (invertible hB ((W t).ν y)).inverse_apply_eq.mpr
  rw [form_apply,data]
  simp only [Newton.project,ho,zero_smul,sub_zero,add_zero]
  exact (normal_rate hkn hw ht hB hr hf he hv ho).symm

theorem compact_data {P : ℝ → WeakLimit.Support (Ambient n) n} (hD : D.Strict)
    (hlim : TendstoUniformlyOn (fun t => iteratedFDeriv ℝ 1 (P t).gauss)
      (iteratedFDeriv ℝ 1 D.gauss) atTop (sphere (0 : Ambient n) 1)) :
    ∃ K : Set (Data n), IsCompact K ∧ (∀ p ∈ K, (form p).IsInvertible) ∧
      ∀ᶠ t in atTop, MapsTo (data (P t)) (sphere (0 : Ambient n) 1) K := by
  let S := sphere (0 : Ambient n) 1
  have hs : IsCompact (data D '' S) :=
    (isCompact_sphere _ _).image_of_continuousOn
      (fun x hx => (smooth_data D ⟨x,hx⟩).continuousAt.continuousWithinAt)
  have ho : IsOpen {p : Data n | (form p).IsInvertible} :=
    ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (smooth_form n).continuous
  have hi : data D '' S ⊆ {p | (form p).IsInvertible} := by
    rintro _ ⟨x,hx,rfl⟩
    exact invertible hD ⟨x,hx⟩
  obtain ⟨δ,hδ,hm⟩ := hs.exists_cthickening_subset_open ho hi
  refine ⟨cthickening δ (data D '' S),hs.cthickening,fun _ hp => hm hp,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with t ht x hx
  refine mem_cthickening_of_dist_le _ (data D x) _ _ (mem_image_of_mem _ hx) ?_
  have h := (ht x hx).le
  have h₁ := D.gauss_smooth ⟨x,hx⟩
  have h₂ := (P t).gauss_smooth ⟨x,hx⟩
  rw [dist_eq_norm,← iteratedFDeriv_sub_apply (h₁.of_le (by simp)) (h₂.of_le (by simp)),
    norm_iteratedFDeriv_one,fderiv_sub (h₁.differentiableAt (by simp))
      (h₂.differentiableAt (by simp))] at h
  rw [dist_comm,data,data,dist_prod_same_left,dist_eq_norm]
  exact h


theorem field_bound {ι : Type} {P : ι → WeakLimit.Support (Ambient n) n}
    {f : ι → Ambient n → ℝ} {m : ℕ} {K : Set (Data n)} (hK : IsCompact K)
    (hi : ∀ p ∈ K, (form p).IsInvertible)
    (hmap : ∀ i, MapsTo (data (P i)) (sphere (0 : Ambient n) 1) K)
    (hP : JetBound (sphere (0 : Ambient n) 1) (fun i => (P i).gauss) (m+1))
    (hf : JetBound (sphere (0 : Ambient n) 1) f (m+1)) :
    JetBound (sphere (0 : Ambient n) 1) (fun i => field (P i) (f i)) m := by
  have hid : JetBound (sphere (0 : Ambient n) 1) (fun _ : ι => id) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl (fun _ _ => contDiffAt_id)
  have he : JetBound (sphere (0 : Ambient n) 1) (fun i => data (P i)) m :=
    hid.pair hP.derivative
  have hc := he.compact_comp (w := coefficient) hK hmap
    (fun p hp => smooth_coefficient (hi p hp))
  have happ : ContDiff ℝ ∞ (fun p : ((Ambient n →L[ℝ] ℝ) →L[ℝ] Ambient n) ×
      (Ambient n →L[ℝ] ℝ) => p.1 p.2) := contDiff_fst.clm_apply contDiff_snd
  exact (hc.pair hf.derivative).smooth_comp happ

end ChristoffelMinkowski.Spherical.NormalDrift

