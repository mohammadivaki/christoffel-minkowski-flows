module

public import ChristoffelMinkowski.GaussEquationCurvature
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Gauss equation in local coordinates

For a parametrization of the hypersurface we differentiate the restrictions
of the coordinate fields. Equality of mixed derivatives implies vanishing
of their Lie bracket. We raise the second index of the second fundamental
form with the inverse of the induced metric.
-/

@[expose] public section
noncomputable section

open Filter Topology VectorField Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.UnitGradient

variable {n : ℕ} {N : Ambient n → Ambient n} {x : Ambient n} {a : Fin n → Ambient n}

/-- Independent tangent vectors form a basis of the tangent hyperplane. -/
theorem tangent_span (hN : UnitGradient N x) (hi : LinearIndependent ℝ a)
    (ht : ∀ i, ⟪N x,a i⟫ = 0) (v : Ambient n) (hv : ⟪N x,v⟫ = 0) :
    ∃ b : Fin n → ℝ, (∑ i, b i • a i) = v := by
  have hk : Submodule.span ℝ (Set.range a) ≤ (innerSL ℝ (N x)).toLinearMap.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (ht i)
  have hn : N x ∉ Submodule.span ℝ (Set.range a) := by
    intro hm
    have hz : ⟪N x,N x⟫ = 0 := LinearMap.mem_ker.mp (hk hm)
    exact one_ne_zero (hN.unit.self_of_nhds.symm.trans hz)
  have hl := hi.finCons hn
  have hd : Fintype.card (Fin (n+1)) = Module.finrank ℝ (Ambient n) := by simp [Ambient]
  let B := Module.Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' hd).ge
  have he : B.repr v 0 • N x + ∑ i, B.repr v i.succ • a i = v := by
    simpa only [Fin.sum_univ_succ, B, Module.Basis.mk_apply,
      Fin.cons_zero, Fin.cons_succ] using B.sum_repr v
  have hc := congrArg (fun w => ⟪N x,w⟫) he
  simp only [inner_add_right, real_inner_smul_right, hN.unit.self_of_nhds, mul_one,
    inner_sum, ht, mul_zero, sum_const_zero, add_zero, hv] at hc
  rw [hc, zero_smul, zero_add] at he
  exact ⟨fun i => B.repr v i.succ, he⟩

/-- The expansion of a tangent vector using the inverse induced metric. -/
theorem tangent_metric_expansion (hN : UnitGradient N x) (hi : LinearIndependent ℝ a)
    (ht : ∀ i, ⟪N x,a i⟫ = 0) (v : Ambient n) (hv : ⟪N x,v⟫ = 0) :
    (∑ m, (∑ q, ⟪v,a q⟫ * (Matrix.gram ℝ a)⁻¹ q m) • a m) = v := by
  obtain ⟨b,hb⟩ := hN.tangent_span hi ht v hv
  have hg := Matrix.mul_nonsing_inv (Matrix.gram ℝ a)
    (isUnit_iff_ne_zero.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hi))
  have hi' (i m : Fin n) : (∑ q, ⟪a i,a q⟫ * (Matrix.gram ℝ a)⁻¹ q m) =
      if i = m then (1:ℝ) else 0 := by
    simpa only [Matrix.mul_apply, Matrix.gram_apply, Matrix.one_apply] using
      congrArg (fun M => M i m) hg
  refine Eq.trans (sum_congr rfl fun m _ => ?_) hb
  congr 1
  rw [← hb]
  simp only [sum_inner, real_inner_smul_left, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hi', mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- Components of the shape operator, with the second index raised. -/
def mixedForm (N : Ambient n → Ambient n) (x : Ambient n) (a : Fin n → Ambient n)
    (i m : Fin n) := ∑ q, form N x (a i) (a q) * (Matrix.gram ℝ a)⁻¹ q m

theorem derivative_expansion (hN : UnitGradient N x) (hi : LinearIndependent ℝ a)
    (ht : ∀ i, ⟪N x,a i⟫ = 0) (i : Fin n) :
    fderiv ℝ N x (a i) = ∑ m, mixedForm N x a i m • a m :=
  (hN.tangent_metric_expansion hi ht _
    ((real_inner_comm _ _).trans (hN.form_normal (a i)))).symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → Ambient n} {p : V} {b : Fin n → V}
    {B : Fin n → Ambient n → Ambient n}

/-- The ambient fields restrict to coordinate vectors of a local parametrization.
The vectors `b i` are constant in the parameter domain. -/
structure CoordinateFrame (N : Ambient n → Ambient n) (F : V → Ambient n) (p : V)
    (b : Fin n → V) (B : Fin n → Ambient n → Ambient n) : Prop where
  param : ContDiffAt ℝ 2 F p
  smooth : ∀ i, ContDiffAt ℝ 2 (B i) (F p)
  restrict : ∀ i, ∀ᶠ q in 𝓝 p, B i (F q) = fderiv ℝ F q (b i)
  tangent : ∀ i, ∀ᶠ q in 𝓝 p, ⟪N (F q),B i (F q)⟫ = 0
  independent : LinearIndependent ℝ (fun i => B i (F p))

namespace CoordinateFrame

variable (h : CoordinateFrame N F p b B)

include h in
theorem derivative (i j : Fin n) :
    fderiv ℝ (B j) (F p) (B i (F p)) = fderiv ℝ (fderiv ℝ F) p (b i) (b j) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) p := h.param.fderiv_right (by norm_num)
  have he : B j ∘ F =ᶠ[𝓝 p] fun q => fderiv ℝ F q (b j) := h.restrict j
  have hr := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p ((h.smooth j).differentiableAt (by norm_num))
      (h.param.differentiableAt (by norm_num)),
    fderiv_clm_apply (hd.differentiableAt one_ne_zero) (differentiableAt_const (b j)),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add] at hr
  rw [(h.restrict i).self_of_nhds]
  exact DFunLike.congr_fun hr (b i)

include h in
theorem commute (i j : Fin n) : lieBracket ℝ (B i) (B j) (F p) = 0 := by
  rw [lieBracket, h.derivative, h.derivative,
    h.param.isSymmSndFDerivAt (by simp) (b i) (b j), sub_self]

include h in
theorem tangentExtension (hN : UnitGradient N (F p)) (i : Fin n) :
    TangentExtension N (B i) (F p) := by
  let f := fun z => ⟪N z,B i z⟫
  have hf : DifferentiableAt ℝ f (F p) :=
    (hN.smooth.differentiableAt (by norm_num)).inner ℝ
      ((h.smooth i).differentiableAt (by norm_num))
  have he : f ∘ F =ᶠ[𝓝 p] fun _ => 0 := h.tangent i
  have hr := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp p hf (h.param.differentiableAt (by norm_num)), fderiv_const_apply] at hr
  have hs (j : Fin n) : fderiv ℝ f (F p) (B j (F p)) = 0 := by
    rw [(h.restrict j).self_of_nhds]
    exact DFunLike.congr_fun hr (b j)
  refine ⟨(h.tangent i).self_of_nhds, fun v hv => ?_⟩
  obtain ⟨c,hc⟩ := hN.tangent_span h.independent
    (fun j => (h.tangent j).self_of_nhds) v hv
  change fderiv ℝ f (F p) v = 0
  rw [← hc]
  simp only [map_sum, map_smul, hs, smul_zero, sum_const_zero]

include h in
theorem gauss (hN : UnitGradient N (F p)) (i j k : Fin n) :
    covDeriv N (B i) (covDeriv N (B j) (B k)) (F p) -
      covDeriv N (B j) (covDeriv N (B i) (B k)) (F p) =
    ∑ m, (form N (F p) (B j (F p)) (B k (F p)) * mixedForm N (F p) (fun r => B r (F p)) i m -
          form N (F p) (B i (F p)) (B k (F p)) * mixedForm N (F p) (fun r => B r (F p)) j m)
          • B m (F p) := by
  have he := hN.derivative_expansion h.independent (fun r => (h.tangent r).self_of_nhds)
  rw [hN.gauss_commutator ((h.smooth i).differentiableAt (by norm_num))
    ((h.smooth j).differentiableAt (by norm_num)) (h.smooth k)
    (h.tangent i).self_of_nhds (h.tangent j).self_of_nhds
    (h.tangentExtension hN k) (h.commute i j), he i, he j]
  simp only [smul_sum, smul_smul, sub_smul, sum_sub_distrib]

include h in
theorem gauss_inner (hN : UnitGradient N (F p)) (i j k l : Fin n) :
    ⟪covDeriv N (B i) (covDeriv N (B j) (B k)) (F p) -
      covDeriv N (B j) (covDeriv N (B i) (B k)) (F p),B l (F p)⟫ =
    form N (F p) (B i (F p)) (B l (F p)) * form N (F p) (B j (F p)) (B k (F p)) -
    form N (F p) (B i (F p)) (B k (F p)) * form N (F p) (B j (F p)) (B l (F p)) :=
  hN.gauss_commutator_inner ((h.smooth i).differentiableAt (by norm_num))
    ((h.smooth j).differentiableAt (by norm_num)) (h.smooth k)
    (h.tangent i).self_of_nhds (h.tangent j).self_of_nhds
    (h.tangentExtension hN k) (h.commute i j) _

end CoordinateFrame
end ChristoffelMinkowski.Spherical.UnitGradient
