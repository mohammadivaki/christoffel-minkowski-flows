module

public import ChristoffelMinkowski.CenteredConvergence
public import ChristoffelMinkowski.GaussEmbedding

/-!
# The dilation after (6.6)

One fixed dilation of the centered family yields convergence in all
orders to a solution of (1.1). We use the same γ as in (6.6).
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}

theorem gauss_dilate (B : WeakLimit.Support (Ambient n) n) {a : ℝ} (ha : 0 < a) :
    (dilate B a ha).gauss = fun u => a • B.gauss u := by
  have he : (dilate B a ha).s = a • B.s := rfl
  funext u
  simp only [WeakLimit.Support.gauss, WeakLimit.Support.sphericalGradient, he,
    fderiv_const_smul_field, Pi.smul_apply, map_smul, smul_apply,
    smul_add, smul_sub, smul_eq_mul, mul_smul]

theorem gauss_deriv_dilate (B : WeakLimit.Support (Ambient n) n)
    {a : ℝ} (ha : 0 < a) (m : ℕ) (u : Directions n) :
    iteratedFDeriv ℝ m (dilate B a ha).gauss u.val =
      a • iteratedFDeriv ℝ m B.gauss u.val := by
  rw [gauss_dilate]
  exact iteratedFDeriv_const_smul_apply' ((B.gauss_smooth u).of_le (by simp))

/-- The scale in (6.6) and the precise condition for the undilated
limit to solve (1.1). The same dilation acts on every time slice. -/
def LimitScale (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n)
    (γ : ℝ) (D : WeakLimit.Support (Ambient n) n) : Prop :=
  ∃ S : WeakLimit.Support (Ambient n) n, S.Strict ∧
    centroid (Approximation.body (fun u => S.s u.val)) = 0 ∧
    γ = pairing (area n) (Embedding.support (W 0).X) (W 0).p /
      pairing (area n) (fun u => S.s u.val) (fun u => φ u.val) ∧
    S.Solves k (fun x => γ * φ x) ∧ (S.Solves k φ ↔ γ = 1) ∧
    D.s = γ ^ (-(1 : ℝ) / k) • S.s ∧
    D.gauss = fun u => γ ^ (-(1 : ℝ) / k) • S.gauss u

theorem unscaled_iff {S : WeakLimit.Support (Ambient n) n} {γ : ℝ}
    (hp : ∀ u : Directions n, 0 < φ u.val) (he : S.Solves k (fun x => γ * φ x)) :
    S.Solves k φ ↔ γ = 1 := by
  constructor
  · intro hs
    obtain ⟨u⟩ := directions_nonempty n
    exact mul_right_cancel₀ (hp u).ne' ((he u).symm.trans ((hs u).trans (one_mul _).symm))
  · rintro rfl u
    exact (he u).trans (one_mul _)

theorem Converges.rescaled (hk : 0 < k) (hφ : ∀ u : Directions n, 0 < φ u.val)
    (h : Converges k φ W) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ (D : WeakLimit.Support (Ambient n) n)
      (B : ℝ → WeakLimit.Support (Ambient n) n), D.Strict ∧ D.Solves k φ ∧
      LimitScale k φ W γ D ∧
      (∀ t, 0 ≤ t → (B t).Strict ∧ range (B t).embedding =
        range (fun y => γ ^ (-(1 : ℝ) / k) • ((W t).X y -
          centroid (Approximation.body (Embedding.support (W t).X))))) ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (B t).gauss)
        (iteratedFDeriv ℝ m D.gauss) atTop (sphere (0 : Ambient n) 1) := by
  obtain ⟨B, D, hr, hs, hz, ht, γ, hγ, hq, hp, _⟩ := h
  let a := γ ^ (-(1 : ℝ) / k)
  have ha : 0 < a := Real.rpow_pos_of_pos hγ _
  have he : Prescribed k (fun u : Directions n => D.s u.val)
      (fun u => pk k (D.radii u)) :=
    fun u => ⟨_, ⟨hs u, D.principal u⟩, rfl⟩
  have hscale : D.Solves k (fun x => γ * φ x) :=
    fun u => congrFun (he.density_unique hp) u
  refine ⟨γ, hγ, dilate D a ha, fun t => dilate (B t) a ha,
    fun u i => mul_pos ha (hs u i),
    fun u => pk_rescale hk hγ (hscale u),
    ⟨D, hs, hz, hq, hscale, unscaled_iff hφ hscale, rfl, gauss_dilate _ ha⟩, ?_, ?_⟩
  · intro t h₀
    refine ⟨fun u i => mul_pos ha ((hr t h₀).1 u i), ?_⟩
    have hh := congrArg (Set.image (fun v => a • v)) (hr t h₀).2
    rw [← range_comp, ← range_comp] at hh
    change range (fun u : Directions n => (dilate (B t) a ha).gauss u.val) = _
    rw [gauss_dilate]
    exact hh.symm
  · intro m
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht m) (ε / a) (div_pos hε ha)] with t h' u hu
    rw [gauss_deriv_dilate D ha m ⟨u,hu⟩, gauss_deriv_dilate (B t) ha m ⟨u,hu⟩,
      dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha, ← dist_eq_norm]
    exact (lt_div_iff₀' ha).mp (h' u hu)

end ChristoffelMinkowski.Spherical
