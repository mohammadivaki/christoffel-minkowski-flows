module

public import ChristoffelMinkowski.SignedGeometry
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Tactic.Ring

/-!
# Geodesics with a parallel orthonormal frame

We solve the ambient system for the point and the frame simultaneously.
The spatial gradient of signed distance is the unit normal. The equations
preserve tangency and all inner products and keep the point in the zero
level set.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical

namespace UnitGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_C2 {f : E → E} {α : ℝ → E}
    (hf : ContDiffAt ℝ 1 f (α 0))
    (hα : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt α (f (α r)) r) :
    ContDiffAt ℝ 2 α 0 := by
  let L : E →L[ℝ] (ℝ →L[ℝ] E) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have he : ∃ U ∈ 𝓝 (0 : ℝ), ∀ r ∈ U, HasFDerivAt α (L (f (α r))) r :=
    eventually_iff_exists_mem.mp (hα.mono fun _ hr => hr.hasFDerivAt)
  have hc : ContDiffAt ℝ 1 α 0 := by
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, he, ?_⟩
    apply contDiffAt_zero.mpr
    have hh := hα.self_of_nhds.continuousAt.eventually (hf.eventually (by simp))
    obtain ⟨U,hU,h⟩ := eventually_iff_exists_mem.mp (hα.and hh)
    exact ⟨U,hU, fun r hr => (L.continuous.continuousAt.comp
      ((h r hr).2.continuousAt.comp (h r hr).1.continuousAt)).continuousWithinAt⟩
  refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, he, ?_⟩
  exact L.contDiff.comp_contDiffAt 0 (hf.comp 0 hc)

private theorem constant {f : ℝ → ℝ} (hf : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f 0 r) :
    ∀ᶠ r in 𝓝 (0 : ℝ), f r = f 0 := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hf
  have hd : DifferentiableOn ℝ f (ball 0 ε) :=
    fun r hr => (h hr).differentiableAt.differentiableWithinAt
  have he : EqOn (deriv f) 0 (ball 0 ε) := fun _ hr => (h hr).deriv
  filter_upwards [ball_mem_nhds (0 : ℝ) hε] with r hr
  exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hd he hr
    (mem_ball_self hε)

variable {n : ℕ} {N : Ambient n → Ambient n} {x : Ambient n} {e : Fin n → Ambient n}

def parallelODE (N : Ambient n → Ambient n) (i : Fin n)
    (p : Ambient n × (Fin n → Ambient n)) : Ambient n × (Fin n → Ambient n) :=
  (p.2 i, fun j => (-form N p.1 (p.2 j) (p.2 i)) • N p.1)

theorem ode_smooth (hN : UnitGradient N x) (e : Fin n → Ambient n) (i : Fin n) :
    ContDiffAt ℝ 1 (parallelODE N i) (x,e) := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ N) x := hN.differential.of_le (by norm_num)
  have hf : ContDiffAt ℝ 1 N x := hN.smooth.of_le (by norm_num)
  refine ContDiffAt.prodMk (by fun_prop) <| contDiffAt_pi.mpr fun j => ?_
  have h₁ := hd.comp (f := Prod.fst) (x,e) contDiffAt_fst
  have h₂ := hf.comp (f := Prod.fst) (x,e) contDiffAt_fst
  exact (((h₁.clm_apply (by fun_prop)).inner ℝ (by fun_prop)).neg).smul h₂

/-- Only the behavior near the initial time matters. -/
structure Parallel (N : Ambient n → Ambient n) (i : Fin n) (x : Ambient n)
    (e : Fin n → Ambient n) where
  z : ℝ → Ambient n
  v : ℝ → Fin n → Ambient n
  start : z 0 = x
  initial : v 0 = e
  smooth : ContDiffAt ℝ 2 z 0
  tangent : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt z (v r i) r
  parallel : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, HasDerivAt (fun s => v s j)
    ((-form N (z r) (v r j) (v r i)) • N (z r)) r

theorem parallel_exists (hN : UnitGradient N x) (e : Fin n → Ambient n) (i : Fin n) :
    Nonempty (Parallel N i x e) := by
  have hs := hN.ode_smooth e i
  obtain ⟨α,hα,ε,hε,h⟩ := hs.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hh : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt α (parallelODE N i (α r)) r :=
    by
    filter_upwards [Ioo_mem_nhds (sub_lt_self (0:ℝ) hε) (lt_add_of_pos_right (0:ℝ) hε)] with r hr
    exact h r hr
  have hc := integral_C2 (α := α) (f := parallelODE N i) (by rwa [hα]) hh
  refine ⟨⟨fun r => (α r).1, fun r => (α r).2, congrArg Prod.fst hα,
    congrArg Prod.snd hα, hc.fst, ?_, ?_⟩⟩
  · filter_upwards [hh] with r hr
    exact (ContinuousLinearMap.fst ℝ (Ambient n) (Fin n → Ambient n)).hasFDerivAt.comp_hasDerivAt r hr
  filter_upwards [hh] with r hr
  exact hasDerivAt_pi.mp
    ((ContinuousLinearMap.snd ℝ (Ambient n) (Fin n → Ambient n)).hasFDerivAt.comp_hasDerivAt r hr)

namespace Parallel

variable {i : Fin n} (G : Parallel N i x e) (hN : UnitGradient N x)
    (ht : ∀ a, ⟪N x,e a⟫ = 0)
    (ho : ∀ a b, ⟪e a,e b⟫ = if a = b then 1 else 0)

theorem tends : Tendsto G.z (𝓝 0) (𝓝 x) := by
  simpa only [G.start] using G.smooth.continuousAt.tendsto

include hN ht in
theorem orthogonal_normal : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ j, ⟪N (G.z r), G.v r j⟫ = 0 := by
  refine eventually_all.mpr fun j => ?_
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => ⟪N (G.z s), G.v s j⟫) 0 r := by
    filter_upwards [G.tangent, G.parallel, G.tends.eventually hN.near] with r hr hs hn
    have hh := (hn.smooth.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hr
    apply (hh.inner ℝ (hs j)).congr_deriv
    rw [Function.comp_apply, real_inner_smul_right, hn.unit.self_of_nhds, form,
      hn.symmetric.self_of_nhds, mul_one, neg_add_cancel]
  filter_upwards [constant hd] with r hr
  simpa only [G.start, G.initial, ht] using hr

include hN ht ho in
theorem orthogonal : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ a b, ⟪G.v r a,G.v r b⟫ = if a = b then 1 else 0 := by
  refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => ⟪G.v s a, G.v s b⟫) 0 r := by
    filter_upwards [G.parallel, G.orthogonal_normal hN ht] with r hr hn
    apply ((hr a).inner ℝ (hr b)).congr_deriv
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (N (G.z r)) (G.v r a),
      hn, hn, mul_zero, mul_zero, zero_add]
  filter_upwards [constant hd] with r hr
  simpa only [G.initial, ho] using hr

include hN ht in
theorem level {d : Ambient n → ℝ} (hd : ∀ᶠ z in 𝓝 x, HasFDerivAt d (innerSL ℝ (N z)) z) :
    ∀ᶠ r in 𝓝 (0 : ℝ), d (G.z r) = d x := by
  have he : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => d (G.z s)) 0 r := by
    filter_upwards [G.tangent, G.orthogonal_normal hN ht, G.tends.eventually hd] with r hr hn hh
    exact ((hh.comp_hasDerivAt r hr).congr_deriv (hn i))
  simpa only [G.start] using constant he

def matrix (s : ℝ) (p q : Fin n) := form N (G.z s) (G.v s p) (G.v s q)

def variation (a : Fin n) (s : ℝ) (p q : Fin n) :=
  third N (G.z s) (G.v s p) (G.v s q) (G.v s a)

include hN in
theorem first : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt G.matrix (G.variation i r) r := by
  filter_upwards [G.tangent, G.parallel, G.tends.eventually hN.near] with r hr hs hn
  refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
  exact hn.form_along (c := fun s => G.v s i) hr (hs p) (hs q)

include hN in
theorem second (a : Fin n) :
    HasDerivAt (G.variation a) (fun p q => covariantSecond N x (e p) (e q) (e a) (e i)) 0 := by
  refine hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ?_
  have hn := (G.tends.eventually hN.near).self_of_nhds
  have hs := G.parallel.self_of_nhds
  apply (hn.third_along G.tangent.self_of_nhds (hs p) (hs q) (hs a)).congr_deriv
  rw [G.start, G.initial]

end Parallel
end UnitGradient
end ChristoffelMinkowski.Spherical
