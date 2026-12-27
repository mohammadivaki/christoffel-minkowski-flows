module

public import ChristoffelMinkowski.WeakCase
import Mathlib.Tactic.Linarith

/-!
# An interior point for the limit in Section 7

The approximating bodies may have no common interior ball. Their limiting
support function is nonnegative, and the prescribed density excludes the
zero function. A contact point in a direction of positive support is
therefore distinct from the origin. Differentiability of the support
prevents two distinct points from lying in one supporting plane. Hence
the midpoint of this contact point and the origin is an interior point.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.WeakLimit

open Homotopy Approximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n k : ℕ} {φ : E → ℝ}

/-- The representatives have positive support individually. Only the upper
bounds on the norms of their ambient derivatives are uniform in j. -/
def FamilyEstimates (n k : ℕ) (ψ : ℕ → E → ℝ) : Prop :=
    ∀ A : ℕ → Support E n, (∀ j, (A j).Strict ∧ (A j).Solves k (ψ j)) →
      ∃ (B : ℕ → Support E n) (U : Set E) (M : ℕ → ℝ),
        (∀ j, (B j).radii = (A j).radii) ∧ IsOpen U ∧ sphere (0 : E) 1 ⊆ U ∧
        (∀ j, ContDiffOn ℝ ∞ (B j).s U) ∧
        ∀ m j, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (B j).s x‖ ≤ M m

def DerivativeEstimates [MeasurableSpace E] (μ : Measure (Sphere E)) (n k : ℕ) (φ : E → ℝ) : Prop :=
  ∀ ψ : ℕ → E → ℝ, (∀ j, StrictData μ k (ψ j)) → SmoothLimit ψ φ →
    FamilyEstimates n k ψ

/-- A limit of uniformly bounded support functions is the support of
the intersection of its supporting half-spaces. Compactness of the contact
points is used separately in each direction. -/
theorem isSupport_of_tendsto [FiniteDimensional ℝ E] {s : ℕ → Sphere E → ℝ} {g : Sphere E → ℝ}
    (hs : ∀ j, ChristoffelMinkowski.Support.IsSupport (body (s j)) (s j))
    (ht : ∀ u, Tendsto (fun j => s j u) atTop (𝓝 (g u)))
    {M : ℝ} (hb : ∀ j u, s j u ≤ M) :
    ChristoffelMinkowski.Support.IsSupport (body g) g := by
  intro u
  choose x hx he using fun j => (hs j u).1
  have hball : ∀ j, x j ∈ closedBall (0 : E) |M| :=
    fun j => (hs j).subset_ball (abs_nonneg M)
      (fun v => (hb j v).trans (le_abs_self _)) (hx j)
  obtain ⟨z, _, σ, hσ, hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have hh (v : Sphere E) : Tendsto (fun j => ⟪x (σ j), v.val⟫) atTop (𝓝 ⟪z, v.val⟫) :=
    hz.inner tendsto_const_nhds
  refine ⟨⟨z, ?_, ?_⟩, ?_⟩
  · intro v
    exact le_of_tendsto_of_tendsto (hh v) ((ht v).comp hσ.tendsto_atTop)
      (Eventually.of_forall fun j => hx (σ j) v)
  · exact tendsto_nhds_unique (hh u)
      (((ht u).comp hσ.tendsto_atTop).congr fun j => (he (σ j)).symm)
  · rintro _ ⟨y, hy, rfl⟩
    exact hy u

/-- If the support vanishes in a direction, differentiating there shows
that the supporting plane meets the body only at the origin. -/
theorem zero_contact {g : E → ℝ} (hn : ∀ u : Sphere E, 0 ≤ g u.val)
    {x : E} (hx : x ∈ body (fun u => g u.val)) {u : Sphere E}
    (hd : DifferentiableAt ℝ g u.val) (hz : g u.val = 0) (he : ⟪x, u.val⟫ = 0) :
    x = 0 := by
  by_contra hx₀
  have hp := norm_pos_iff.mpr hx₀
  let v : Sphere E := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hp.ne']⟩
  have ho : ⟪u.val, v.val⟫ = 0 := by
    change ⟪u.val, ‖x‖⁻¹ • x⟫ = 0
    rw [real_inner_smul_right, real_inner_comm, he, mul_zero]
  let c := fun t => (circle u v ho t).val
  have hc : HasDerivAt c v.val 0 := by
    simpa [c, circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
  have hc₀ : c 0 = u.val := by simp [c, circle]
  have hg : DifferentiableAt ℝ g (c 0) := hc₀.symm ▸ hd
  have hder := hg.hasFDerivAt.comp_hasDerivAt 0 hc
  have hm : IsLocalMin (g ∘ c) 0 := by
    refine Eventually.of_forall fun t => ?_
    rw [Function.comp_apply, hc₀, hz]
    exact hn (circle u v ho t)
  have hm' : IsLocalMin (fun t => (g ∘ c) t - ⟪x, c t⟫) 0 := by
    refine Eventually.of_forall fun t => ?_
    simp only [Function.comp_apply, hc₀, hz, he, sub_zero]
    exact sub_nonneg.mpr (hx _)
  have h := hm'.hasDerivAt_eq_zero (hder.sub ((hasDerivAt_const _ x).inner ℝ hc))
  simp only [hm.hasDerivAt_eq_zero hder, inner_zero_left, add_zero, zero_sub, neg_eq_zero] at h
  change ⟪x, ‖x‖⁻¹ • x⟫ = 0 at h
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne'] at h
  exact hp.ne' h

/-- The midpoint of the origin and a nonzero point of the body satisfies
all the strict support inequalities. -/
theorem midpoint_positive {g : E → ℝ} (hn : ∀ u : Sphere E, 0 ≤ g u.val)
    (hd : ∀ u : Sphere E, DifferentiableAt ℝ g u.val)
    {x : E} (hx : x ∈ body (fun u => g u.val)) (hx₀ : x ≠ 0) (u : Sphere E) :
    0 < g u.val - ⟪(1 / 2 : ℝ) • x, u.val⟫ := by
  rw [real_inner_smul_left]
  have hx' : ⟪x, u.val⟫ ≤ g u.val := hx u
  by_contra! h
  exact hx₀ (zero_contact hn hx (hd u) (by linarith [hn u]) (by linarith [hn u]))

/-- An identically zero support has zero radius in each principal
direction, so its elementary symmetric polynomial vanishes for k > 0. -/
theorem support_ne_zero {g : Sphere E → ℝ} {u : Sphere E} {r : Fin n → ℝ}
    {e : OrthonormalBasis (Fin n) ℝ (ℝ ∙ u.val)ᗮ} (hk : 0 < k)
    (hp : 0 < pk k r) (hr : ∀ (v : Sphere E) (ho : ⟪u.val, v.val⟫ = 0),
      HasRadius u v ho g (∑ i, r i * ⟪e i, tangent u v ho⟫ ^ 2)) : g ≠ (fun _ => 0) := by
  intro h
  have hr₀ : r = fun _ => 0 := by
    funext i
    let w : Sphere E := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
    have hw : ⟪u.val, w.val⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    have ht : tangent u w hw = e i := rfl
    have h₀ : HasRadius u w hw g 0 := by
      rw [h]
      refine ⟨fun _ => 0, Eventually.of_forall (fun t => hasDerivAt_const t 0), ?_⟩
      rw [sub_self]
      exact hasDerivAt_const _ _
    have hi := Spherical.radius_unique (hr w hw) h₀
    rw [ht] at hi
    simpa only [e.inner_eq_ite, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0),
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hi
  rw [hr₀, pk_const, zero_pow hk.ne', mul_zero] at hp
  exact lt_irrefl _ hp

/-- The density of the limit rules out collapse to the origin. A single
translation of the limit then gives a positive representative. -/
theorem FamilyEstimates.precompact [FiniteDimensional ℝ E]
    {ψ : ℕ → E → ℝ} (h : FamilyEstimates n k ψ) (hk : 0 < k)
    (hp : ∀ u : Sphere E, 0 < φ u.val) (hlim : SmoothLimit ψ φ) : PrecompactFamily n k ψ := by
  intro A hA
  obtain ⟨B, U, M, hr, hu, hsu, hd, hb⟩ := h A hA
  obtain ⟨σ, g, hσ, hg, ht⟩ := Compactness.sphere_subseq (f := fun j => (B j).s) hu hsu hd hb
  have he : SmoothLimit (fun j => (B (σ j)).s) g := ht
  choose q b hq hrq hprincipal using fun u : Sphere E =>
    limit_at_normal (fun j => B (σ j)) he u (hg _ u.prop)
  have hrad (u : Sphere E) : Tendsto (fun j => (A (σ j)).radii u) atTop (𝓝 (q u)) :=
    (hrq u).congr (fun j => congrFun (hr (σ j)) u)
  have hdens (u : Sphere E) : pk k (q u) = φ u.val :=
    tendsto_nhds_unique (((continuous_pk k).tendsto _).comp (hrad u))
      (((hlim.pointwise u).comp hσ.tendsto_atTop).congr (fun j => ((hA (σ j)).2 u).symm))
  have hn (u : Sphere E) : 0 ≤ g u.val :=
    ge_of_tendsto (he.pointwise u) (Eventually.of_forall fun j => ((B (σ j)).positive u).le)
  have hsupp : ChristoffelMinkowski.Support.IsSupport (body (fun u => g u.val))
      (fun u => g u.val) := by
    refine isSupport_of_tendsto (s := fun j u => (B (σ j)).s u.val)
      (M := M 0) ?_ he.pointwise ?_
    · intro j
      have hB : (B (σ j)).Strict := by
        intro u i
        rw [hr]
        exact (hA _).1 u i
      apply isSupport_of_radius (fun u => ((B (σ j)).smooth u).differentiableAt (by simp))
        (B (σ j)).positive
      intro u v ho
      obtain ⟨r, hr', hr''⟩ := (B (σ j)).strict_hessian hB u v ho
      exact ⟨r, hr'.le, hr''⟩
    · intro j u
      have h₀ := hb 0 (σ j) u.val (hsu u.prop)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₀
      exact (le_abs_self _).trans h₀
  obtain ⟨z, hz⟩ : ∃ z : E, ∀ u : Sphere E, 0 < g u.val - ⟪z, u.val⟫ := by
    by_cases hne : ∃ v : Sphere E, g v.val ≠ 0
    · obtain ⟨v, hv⟩ := hne
      obtain ⟨x, hx, hxv⟩ := (hsupp v).1
      have hx₀ : x ≠ 0 := by
        rintro rfl
        exact hv (hxv.symm.trans (inner_zero_left _))
      exact ⟨_, midpoint_positive hn (fun u => (hg _ u.prop).differentiableAt (by simp)) hx hx₀⟩
    · push Not at hne
      refine ⟨0, fun u => ?_⟩
      exact (support_ne_zero hk ((hp u).trans_eq (hdens u).symm) (hprincipal u)
        (funext hne)).elim
  let S : Support E n := {
    s := fun w => g w - ⟪z, w⟫
    smooth := fun u => (hg _ u.prop).sub (contDiffAt_const.inner ℝ contDiffAt_id)
    positive := hz
    radii := q
    ordered := hq
    principal := fun u => ⟨b u, fun v ho => by
      simpa only [interpolate_one, sub_self, zero_add, one_mul] using!
        radius_interpolate u v ho (τ := 1) z (hprincipal u v ho)⟩ }
  exact ⟨S, σ, hσ, hrad⟩

theorem DerivativeEstimates.precompact [FiniteDimensional ℝ E] [MeasurableSpace E]
    {μ : Measure (Sphere E)} (h : DerivativeEstimates μ n k φ)
    (hk : 0 < k) (hp : ∀ u : Sphere E, 0 < φ u.val) : Precompact μ n k φ := by
  exact fun ψ hs hlim => (h ψ hs hlim).precompact hk hp hlim

end ChristoffelMinkowski.WeakLimit
