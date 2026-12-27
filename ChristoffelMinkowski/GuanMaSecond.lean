module

public import ChristoffelMinkowski.GuanMaTrace
public import ChristoffelMinkowski.GuanMaEstimates
import Mathlib.Tactic.Linarith

/-!
# Uniform second derivative bounds for the Christoffel–Minkowski equation

The spherical C¹,¹ bound on the data controls two derivatives of the
extension constant along rays. We apply the trace estimate to the
normalized root of the data. A great circle comparison bounds the width
by twice the largest radius, and hence bounds the support and its gradient.
We also obtain uniform ellipticity on the resulting compact set of radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Newton Continuation

variable {n k ℓ : ℕ} {δ M : ℝ} {ψ : Ambient n → ℝ}

private theorem unit_scale {c : ℝ} (hc : 0 < c) (x : Ambient n) :
    unit (c • x) = unit x := by
  simp only [unit, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv_rev, smul_smul]
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

private theorem radial_one (hs : Smooth ψ) {x : Ambient n} (hx : x ≠ 0) :
    iteratedFDeriv ℝ 1 (ψ ∘ unit) x =
      ‖x‖⁻¹ • iteratedFDeriv ℝ 1 (ψ ∘ unit) (unit x) := by
  let c := ‖x‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hx)
  let u : Directions n := ⟨unit x, unit_mem hx⟩
  have hf : ContDiffAt ℝ ∞ (ψ ∘ unit) u.val := by
    refine ContDiffAt.comp (f := unit) _ ?_ (unit_smooth (norm_ne_zero_iff.mp (by simp)))
    rw [unit_dir]
    exact hs u
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt.comp (f := fun z => c • z) x
    ((hasFDerivAt_id x).const_smul c)
  have he : ψ ∘ unit =ᶠ[𝓝 x] (ψ ∘ unit) ∘ fun z => c • z :=
    Eventually.of_forall fun z => by simp [unit_scale hc]
  ext w
  rw [iteratedFDeriv_one_apply, he.fderiv_eq, hd.fderiv, smul_apply,
    iteratedFDeriv_one_apply]
  simp [u, c]

/-- At the endpoint ℓ = 1, use the Lipschitz estimate for the first
derivatives on the sphere and their homogeneity of degree −1. -/
theorem DataBound.two (h : DataBound ℓ δ M ψ) (hl : 1 ≤ ℓ) (hM : 0 < M) (u : Directions n) :
    ‖iteratedFDeriv ℝ 2 (ψ ∘ unit) u.val‖ ≤ 4*M := by
  rcases hl.eq_or_lt with rfl | hl
  · rw [← norm_fderiv_iteratedFDeriv (n := 1)]
    refine norm_fderiv_le_of_lip' ℝ (by positivity) ?_
    have ht := (tube_open n).mem_nhds (tube_sphere n u.prop)
    filter_upwards [ht] with x hx
    let v : Directions n := ⟨unit x, unit_mem (tube_ne hx)⟩
    let d := ‖x-u.val‖
    have hs : |‖x‖ - 1| ≤ d := by simpa [d] using abs_norm_sub_norm_le x u.val
    have hv : ‖x‖ • v.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr (tube_ne hx)) x
    have hvx : ‖v.val - x‖ ≤ d := by
      conv_lhs => arg 1; rhs; rw [← hv]
      conv_lhs => arg 1; lhs; rw [← one_smul ℝ v.val]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere, mul_one, abs_sub_comm]
      exact hs
    have hxu : ‖v.val - u.val‖ ≤ 2*d := by
      linarith [norm_sub_le_norm_sub_add_norm_sub v.val x u.val,
        show ‖x-u.val‖ = d from rfl]
    have hlip := h.lip v u
    rw [dist_eq_norm, dist_eq_norm] at hlip
    have hb : |‖x‖⁻¹ - 1| ≤ 2*d := by
      have hp : (1 / 2 : ℝ) < ‖x‖ := hx.1
      have hp' : 0 < ‖x‖ := by linarith
      rw [← one_div, div_sub_one hp'.ne', abs_div, abs_of_pos hp', abs_sub_comm]
      exact (div_le_iff₀ hp').mpr (hs.trans (by nlinarith [abs_nonneg (‖x‖ - 1)]))
    let g := iteratedFDeriv ℝ 1 (ψ ∘ unit)
    refine (norm_sub_le_norm_sub_add_norm_sub (g x) (g v.val) (g u.val)).trans ?_
    have h₁ : ‖g x - g v.val‖ ≤ 2*d*M := by
      rw [show g x = ‖x‖⁻¹ • g v.val from radial_one h.smooth (tube_ne hx)]
      conv_lhs => arg 1; rhs; rw [← one_smul ℝ (g v.val)]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hb (h.jets _ le_rfl v) (norm_nonneg _) (by positivity)
    have h₂ : ‖g v.val - g u.val‖ ≤ M*(2*d) :=
      hlip.trans (mul_le_mul_of_nonneg_left hxu hM.le)
    exact (add_le_add h₁ h₂).trans_eq (by unfold d; ring)
  · exact (h.jets 2 hl u).trans (by linarith)

/-- A single bound on the normalized right-hand sides and their first
two derivatives, over the whole class of data. -/
theorem root_jets (hkn : k ≤ n) (hl : 1 ≤ ℓ) (hδ : 0 < δ) (hM : 0 < M) :
    JetBound (sphere (0 : Ambient n) 1)
      (fun p : {ψ : Ambient n → ℝ // DataBound ℓ δ M ψ} =>
        normalizedRoot n k ∘ p.val ∘ unit) 2 := by
  let I := {ψ : Ambient n → ℝ // DataBound ℓ δ M ψ}
  have h : JetBound (sphere (0 : Ambient n) 1) (fun p : I => p.val ∘ unit) 2 := by
    refine ⟨fun p x hx => ?_, fun i hi => ⟨4*M, fun p x hx => ?_⟩⟩
    · have hp : ContDiffAt ℝ ∞ p.val (unit x) := p.prop.smooth
        ⟨_, unit_mem (tube_ne (tube_sphere n hx))⟩
      exact hp.comp _ (unit_smooth (tube_ne (tube_sphere n hx)))
    · rcases hi.eq_or_lt with rfl | hi
      · exact p.prop.two hl hM ⟨x,hx⟩
      · exact (p.prop.jets i (by omega) ⟨x,hx⟩).trans (by linarith)
  refine h.compact_comp (w := normalizedRoot n k) (isCompact_Icc (a := δ) (b := M)) ?_ ?_
  · intro p x hx
    have hm := p.prop.jets 0 (Nat.zero_le _) ⟨x,hx⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hm
    refine ⟨?_, (le_abs_self _).trans hm⟩
    rw [Function.comp_apply, unit_dir (⟨x,hx⟩ : Directions n)]
    exact p.prop.lower _
  · intro y hy
    exact (contDiffAt_id.div_const (n.choose k : ℝ)).rpow_const_of_ne
      (div_pos (hδ.trans_le hy.1) (Nat.cast_pos.mpr (Nat.choose_pos hkn))).ne'

theorem uniform_trace (hk : 0 < k) (hkn : k ≤ n) (hl : 1 ≤ ℓ) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ R > 0, ∀ ψ : Ambient n → ℝ, DataBound ℓ δ M ψ →
      ∀ B : WeakLimit.Support (Ambient n) n, B.Strict → B.Solves k ψ →
      ∀ u, pk 1 (B.radii u) ≤ R := by
  obtain ⟨C,hC,hb⟩ := (root_jets hkn hl hδ hM).uniform
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans_le hkn)
  have hc : 0 < C := one_pos.trans_le hC
  refine ⟨n*C + n*(C+C), by positivity, fun ψ h B hs he => ?_⟩
  let f := normalizedRoot n k ∘ ψ ∘ unit
  let p : {ψ : Ambient n → ℝ // DataBound ℓ δ M ψ} := ⟨ψ,h⟩
  have hf : Smooth f := fun u => (root_jets hkn hl hδ hM).smooth p _ u.prop
  have heq (u : Directions n) : normalizedRoot n k (pk k (B.radii u)) = f u.val := by
    simp [f, he u]
  obtain ⟨u,hu⟩ := trace_estimate hk hkn hs hf heq
  have hb' (i : ℕ) (hi : i ≤ 2) : ‖iteratedFDeriv ℝ i f u.val‖ ≤ C := hb i hi p _ u.prop
  have h₀ := hb' 0 (by decide)
  have h₁ := hb' 1 (by decide)
  have h₂ := hb' 2 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at h₂
  have ha : fderiv ℝ f u.val u.val ≤ C := by
    have hh := (fderiv ℝ f u.val).le_opNorm u.val
    rw [norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans h₁)
  have hd (j : Fin n) : -(C + C) ≤
      fderiv ℝ (fderiv ℝ f) u.val (direction B u j) (direction B u j) -
        fderiv ℝ f u.val u.val := by
    let D := fderiv ℝ (fderiv ℝ f) u.val
    let w := direction B u j
    have hw : ‖w‖ = 1 := (basis B u).norm_eq_one _
    have h₃ := D.le_opNorm w
    have h₄ := (D w).le_opNorm w
    rw [hw, mul_one] at h₃ h₄
    rw [Real.norm_eq_abs, abs_le] at h₄
    change -(C+C) ≤ D w w - _
    exact sub_le_sub (show -C ≤ D w w from (neg_le_neg (h₃.trans h₂)).trans h₄.1) ha
      |>.trans' (by linarith)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hd j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact fun v => (hu v).trans (by
    linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₀) hn.le])

section Support

open Homotopy
variable {B : WeakLimit.Support (Ambient n) n} {R : ℝ}

theorem radii_le (hs : B.Strict) (ht : ∀ u, pk 1 (B.radii u) ≤ R) (u : Directions n) (i : Fin n) :
    B.radii u i ≤ R := by
  refine le_trans ?_ (ht u)
  rw [pk_one]
  exact Finset.single_le_sum (fun j _ => (hs u j).le) (Finset.mem_univ _)

theorem angular_radius (hs : B.Strict) (ht : ∀ u, pk 1 (B.radii u) ≤ R)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    ∃ r ∈ Icc 0 R, HasRadius u v ho (fun z => B.s z.val) r := by
  obtain ⟨e,he⟩ := B.principal u
  refine ⟨_,⟨Finset.sum_nonneg fun i _ => mul_nonneg (hs u i).le (sq_nonneg _),?_⟩,he v ho⟩
  have hn : ‖WeakLimit.tangent u v ho‖ = 1 := norm_eq_of_mem_sphere v
  calc
    _ ≤ ∑ i, R * ⟪e i, WeakLimit.tangent u v ho⟫ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (radii_le hs ht u i) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, e.sum_sq_inner_right, hn, one_pow, mul_one]

/-- Comparison along a semicircle for the function R − s gives an upper
bound for the width in every direction. -/
theorem width_le (hn : 0 < n) (hs : B.Strict) (ht : ∀ u, pk 1 (B.radii u) ≤ R)
    (u : Directions n) : B.s u.val + B.s (-u).val ≤ 2*R := by
  let g (w : Directions n) := R - B.s w.val
  have h (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
      ∃ r ≥ 0, HasRadius u v ho g r := by
    obtain ⟨r, hr, d,hd,hdd⟩ := angular_radius hs ht u v ho
    refine ⟨R-r, sub_nonneg.mpr hr.2, fun t => -d t, ?_, ?_⟩
    · filter_upwards [hd] with t ht
      exact ht.const_sub _
    exact hdd.neg.congr_deriv (by unfold g; ring)
  let v := Parallel.axis B u ⟨0,hn⟩
  have ho : ⟪u.val,v.val⟫ = 0 := perpendicular B u _
  have hπ := Approximation.comparison (g := fun t => g (circle u v ho t))
    (right_mem_Icc.mpr pi_pos.le) (Approximation.radius_along_circle h u v ho)
  simp [g,circle] at hπ
  rw [coe_neg_sphere]
  linarith

theorem support_le (hn : 0 < n) (hs : B.Strict) (ht : ∀ u, pk 1 (B.radii u) ≤ R)
    (u : Directions n) : B.s u.val ≤ 2*R :=
  (le_add_of_nonneg_right (B.positive (-u)).le).trans (width_le hn hs ht u)

/-- The derivative in any unit tangent direction is a component of the
point of contact, which lies in the same closed ball. -/
theorem gradient_le (hn : 0 < n) (hs : B.Strict) (ht : ∀ u, pk 1 (B.radii u) ≤ R)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) : |fderiv ℝ B.s u.val v.val| ≤ 2*R := by
  have hm := B.gauss_mem (B.body_support hs) u
  have hg := (B.body_support hs).subset_ball
    ((B.positive u).le.trans (support_le hn hs ht u)) (support_le hn hs ht) hm
  rw [B.derivative_at_contact (B.body_support hs) hm u (B.gauss_normal u) v ho]
  exact (abs_real_inner_le_norm _ _).trans (by
    rw [norm_eq_of_mem_sphere, mul_one]
    exact mem_closedBall_zero_iff.mp hg)

theorem hessian_le (hn : 0 < n) (hs : B.Strict) (ht : ∀ u, pk 1 (B.radii u) ≤ R)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    |hess B.s u (WeakLimit.tangent u v ho) (WeakLimit.tangent u v ho)| ≤ 2*R := by
  obtain ⟨r,hr,h⟩ := angular_radius hs ht u v ho
  have he := radius_unique h (has_radius B.smooth u v ho)
  rw [abs_le]
  constructor <;> linarith [hr.1, hr.2, support_le hn hs ht u, B.positive u]

end Support

/-- The diagonal differential used in the trace estimate is the actual
derivative of G on its positive domain. -/
theorem linear_derivative (hk : 0 < k) (hkn : k ≤ n) {x : Fin n → ℝ} (hx : 0 < pk k x) :
    HasFDerivAt (normalizedRoot n k ∘ pk k) (linear k x) x := by
  have hc : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have he : HasDerivAt (normalizedRoot n k)
      (normalizedRoot n k (pk k x) / ((k : ℝ) * pk k x)) (pk k x) := by
    refine ((((hasDerivAt_id' (pk k x)).div_const (n.choose k : ℝ)).rpow_const
      (p := (k : ℝ)⁻¹) (.inl (div_pos hx hc).ne')).congr_deriv ?_)
    rw [Real.rpow_sub_one (div_pos hx hc).ne', normalizedRoot]
    field_simp
  exact he.comp_hasFDerivAt _ (differentiable_pk _ _).hasFDerivAt

/-- Uniform ellipticity up to the boundary of the nonnegative orthant
as long as the k-th density has a fixed positive lower bound. -/
theorem uniform_ellipticity (hk : 0 < k) (hkn : k ≤ n) (hδ : 0 < δ) (R : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x : Fin n → ℝ, (∀ i, x i ∈ Icc 0 R) → δ ≤ pk k x →
      ∀ i, fderiv ℝ (normalizedRoot n k ∘ pk k) x (Pi.single i 1) ∈ Icc a b := by
  let K : Set (Fin n → ℝ) := Icc 0 (fun _ => R) ∩ pk k ⁻¹' Ici δ
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_Ici.preimage (continuous_pk _))
  let D := fun p : (Fin n → ℝ) × Fin n =>
    fderiv ℝ (normalizedRoot n k ∘ pk k) p.1 (Pi.single p.2 1)
  have hc : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hp (x) (hx : x ∈ K) : 0 < pk k x := hδ.trans_le hx.2
  have hD : ContinuousOn D (K ×ˢ univ) := by
    have hg (x) (hx : x ∈ K) : ContDiffAt ℝ ∞ (normalizedRoot n k ∘ pk k) x :=
      ((contDiff_pk k).contDiffAt.div_const _).rpow_const_of_ne (div_pos (hp x hx) hc).ne'
    intro p h
    exact ((((hg p.1 h.1).fderiv_right (m := ∞) (by simp)).continuousAt.comp
      (f := Prod.fst) continuousAt_fst).clm_apply
      (((continuous_of_discreteTopology (f := fun i : Fin n =>
        (Pi.single i 1 : Fin n → ℝ))).comp continuous_snd).continuousAt)).continuousWithinAt
  have hpos (p) (hp' : p ∈ K ×ˢ (univ : Set (Fin n))) : 0 < D p := by
    have h := hp p.1 hp'.1
    unfold D
    rw [(linear_derivative hk hkn h).fderiv, linear, smul_apply, smul_eq_mul]
    exact mul_pos (div_pos (root_pos hkn h) (mul_pos (Nat.cast_pos.mpr hk) h))
      (pk_partial_pos hk hp'.1.1.1 h p.2)
  obtain ⟨a,ha,hl⟩ := (hK.prod isCompact_univ).exists_forall_le' hD hpos
  obtain ⟨b,hb⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hD
  refine ⟨a,b,ha,fun x hx hp i => ?_⟩
  have hm : (x,i) ∈ K ×ˢ (univ : Set (Fin n)) :=
    ⟨⟨⟨fun j => (hx j).1,fun j => (hx j).2⟩,hp⟩,trivial⟩
  exact ⟨hl _ hm,(le_abs_self _).trans (hb _ hm)⟩

/-- Bounds for the intrinsic derivatives of the solution and the
eigenvalues of the linearized equation. -/
structure Control (k : ℕ) (R a b : ℝ) (B : WeakLimit.Support (Ambient n) n) : Prop where
  value : ∀ u : Directions n, B.s u.val ≤ 2*R
  gradient : ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 → |fderiv ℝ B.s u.val v.val| ≤ 2*R
  hessian : ∀ (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0),
    |hess B.s u (WeakLimit.tangent u v ho) (WeakLimit.tangent u v ho)| ≤ 2*R
  radius : ∀ u i, B.radii u i ≤ R
  elliptic : ∀ u i, fderiv ℝ (normalizedRoot n k ∘ pk k)
    (B.radii u) (Pi.single i 1) ∈ Icc a b

/-- Uniform second order estimates require only positivity of the support,
which holds in particular in the Steiner normalization. -/
theorem second_order (hk : 0 < k) (hkn : k ≤ n) (hl : 1 ≤ ℓ) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ R a b : ℝ, 0 < R ∧ 0 < a ∧ ∀ ψ : Ambient n → ℝ, DataBound ℓ δ M ψ →
      ∀ B : WeakLimit.Support (Ambient n) n, B.Strict → B.Solves k ψ → Control k R a b B := by
  obtain ⟨R,hR,ht⟩ := uniform_trace hk hkn hl hδ hM
  obtain ⟨a,b,ha,hell⟩ := uniform_ellipticity hk hkn hδ R
  refine ⟨R,a,b,hR,ha,fun ψ hd B hs he => ?_⟩
  have hu := ht ψ hd B hs he
  have hn := hk.trans_le hkn
  exact ⟨support_le hn hs hu,gradient_le hn hs hu,hessian_le hn hs hu,radii_le hs hu,
    fun u => hell _ (fun i => ⟨(hs u i).le,radii_le hs hu u i⟩)
      ((hd.lower u).trans_eq (he u).symm)⟩

end ChristoffelMinkowski.GuanMa
