module

public import ChristoffelMinkowski.Sphere
public import ChristoffelMinkowski.SupportCriterion

/-!
# From a compact translated flow to the prescribed equation

The paths x and z describe the flow before and after translation.
Their values on the unit sphere are S (x t) and S (z t). The hypotheses
on the compact family concern geometry and regularity. Neither convergence
nor the existence of a stationary state is assumed.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski.Spherical

open Set MeasureTheory Filter Topology WeakLimit
open scoped RealInnerProductSpace ContDiff

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ}

/-- The linear functions on the sphere are the changes in support function
under translation. -/
def linear (n : ℕ) : Ambient n →ₗ[ℝ] C(Directions n, ℝ) where
  toFun c := ⟨fun u => ⟪c, (u : Ambient n)⟫, continuous_const.inner continuous_subtypeVal⟩
  map_add' c d := by ext u; exact inner_add_left (𝕜 := ℝ) c d (u : Ambient n)
  map_smul' a c := by ext u; exact real_inner_smul_left c (u : Ambient n) a

/-- Dilations preserve the choice and ordering of the principal directions. -/
def dilate (B : Support (Ambient n) n) (a : ℝ) (ha : 0 < a) : Support (Ambient n) n where
  s w := a * B.s w
  smooth u := contDiffAt_const.mul (B.smooth u)
  positive u := mul_pos ha (B.positive u)
  radii u i := a * B.radii u i
  ordered u _ _ h := mul_le_mul_of_nonneg_left (B.ordered u h) ha.le
  principal u := by
    obtain ⟨e, hr⟩ := B.principal u
    refine ⟨e, fun v hv => ?_⟩
    simpa only [Finset.mul_sum, mul_assoc] using radius_scale a (hr v hv)

/-- Analytic and geometric inputs for the last part of Theorem 1.1.
The space E can carry a norm which controls the support function and its
second derivatives. Elements of K represent translated smooth hypersurfaces. -/
structure CompactFlow (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (φ : Ambient n → ℝ) where
  S : E →L[ℝ] C(Directions n, ℝ)
  P : E → C(Directions n, ℝ)
  x : ℝ → E
  z : ℝ → E
  motion : ∀ t : ℝ, 0 ≤ t → FlowAt (area n) k (fun u => φ u.val) S P x t
  translate : ∀ t : ℝ, 0 ≤ t → S (z t) - S (x t) ∈ (linear n).range
  invariant : ∀ y w, S y - S w ∈ (linear n).range → P y = P w
  K : Set E
  compact : IsCompact K
  mem : ∀ t : ℝ, 0 ≤ t → z t ∈ K
  continuous : ContinuousOn P K
  unique : InjOn P K
  B : E → Support (Ambient n) n
  values : ∀ y ∈ K, ∀ u, S y u = (B y).s u.val
  density : ∀ y ∈ K, ∀ u, P y u = pk k ((B y).radii u)
  strict : ∀ y ∈ K, (B y).Strict

namespace CompactFlow

variable (F : CompactFlow E k φ)

theorem translated (hm : (∫ u : Directions n, φ u.val • u.val ∂area n) = 0)
    (hc : Continuous (fun u : Directions n => φ u.val)) :
    TranslatedFlow (area n) k (fun u => φ u.val) F.S F.P F.x F.z := by
  refine ⟨F.motion, ?_, ?_⟩
  · intro t ht a
    apply F.invariant
    rw [map_add, map_smul, map_sub, add_sub_cancel_left]
    exact (linear n).range.smul_mem a (F.translate t ht)
  · intro t ht
    obtain ⟨c, he⟩ := F.translate t ht
    rw [map_sub, ← he]
    exact moment_pairing (area n) continuous_subtypeVal hc hm c

theorem limit (hk : 0 < k) (hkn : k ≤ n) (hd : StrictData (area n) k φ) :
    ∃ y ∈ F.K, Tendsto F.z atTop (𝓝 y) ∧ ∃ γ : ℝ, 0 < γ ∧
      γ = pairing (area n) (F.S (F.x 0)) (F.P (F.x 0)) /
        pairing (area n) (F.S y) (fun u => φ u.val) ∧
      (∀ u, F.P y u = γ * φ u.val) ∧
      ∃ B : Support (Ambient n) n, B.Strict ∧ B.Solves k φ ∧
        ∀ u : Directions n, B.s u.val = γ ^ (-(1 : ℝ) / k) * F.S y u := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  have h := F.translated hd.moment hφ.cont
  have hp (y : E) (hy : y ∈ F.K) : Positive (F.P y) := by
    refine ⟨(F.P y).continuous, fun u => ?_⟩
    rw [F.density y hy u]
    exact pk_pos hkn (F.strict y hy u)
  have hs (y : E) (hy : y ∈ F.K) : Positive (F.S y) := by
    refine ⟨(F.S y).continuous, fun u => ?_⟩
    rw [F.values y hy u]
    exact (F.B y).positive u
  let L := (linear n).range
  have : IsClosed (↑L : Set C(Directions n, ℝ)) := L.isClosed_of_finiteDimensional
  have hu : UniformContinuous L.mkQ :=
    uniformContinuous_of_continuousAt_zero _ L.continuous_mkQ.continuousAt
  have hi : InjOn (L.mkQ ∘ F.S) F.K := fun y hy w hw he =>
    F.unique hy hw (F.invariant y w ((Submodule.Quotient.eq L).mp he))
  obtain ⟨y, hy, ht, hc, he⟩ := convergence_of_compact_flow hk hφ h F.compact
    F.mem F.continuous hp hs F.unique L.mkQ hu hi
    (fun t h₀ => (Submodule.Quotient.eq L).mpr (F.translate t h₀))
  let γ := pairing (area n) (F.S (F.x 0)) (F.P (F.x 0)) /
    pairing (area n) (F.S y) (fun u => φ u.val)
  have hg : 0 < γ := by
    unfold γ
    rw [← hc]
    exact div_pos (((hs y hy).mul (hp y hy)).integral_pos _) (((hs y hy).mul hφ).integral_pos _)
  have ha := Real.rpow_pos_of_pos hg (-(1 : ℝ) / k)
  refine ⟨y, hy, ht, γ, hg, rfl, he, dilate (F.B y) _ ha,
    fun u i => mul_pos ha (F.strict y hy u i), ?_, ?_⟩
  · intro u
    exact pk_rescale hk hg ((F.density y hy u).symm.trans (he u))
  · intro u
    rw [F.values y hy u]
    rfl

end CompactFlow

theorem prescribed_of_solution {B : Support (Ambient n) n} (hs : B.Strict)
    (he : B.Solves k φ) :
    Prescribed k (fun u => B.s u.val) (fun u => φ u.val) :=
  fun u => ⟨B.radii u, ⟨hs u, B.principal u⟩, he u⟩

/-- Smooth convergence of the support functions when the compact family
has jointly continuous spatial derivatives of all orders. -/
theorem CompactFlow.smooth_limit (F : CompactFlow E k φ)
    (hk : 0 < k) (hkn : k ≤ n) (hd : StrictData (area n) k φ)
    (hreg : ∀ m : ℕ, ContinuousOn
      (fun p : E × Ambient n => iteratedFDeriv ℝ m (F.B p.1).s p.2)
      (F.K ×ˢ Metric.sphere (0 : Ambient n) 1)) :
    ∃ y ∈ F.K, Tendsto F.z atTop (𝓝 y) ∧
      (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (F.B (F.z t)).s)
        (iteratedFDeriv ℝ m (F.B y).s) atTop (Metric.sphere (0 : Ambient n) 1)) ∧
      ∃ γ : ℝ, 0 < γ ∧
        Prescribed k (F.S y) (fun u => γ * φ u.val) ∧
        Prescribed k (fun u => γ ^ (-(1 : ℝ) / k) * F.S y u) (fun u => φ u.val) := by
  obtain ⟨y, hy, ht, γ, hg, _, he, B, hs, hsol, hB⟩ := F.limit hk hkn hd
  refine ⟨y, hy, ht, ?_, γ, hg, ?_, ?_⟩
  · intro m
    have htk : Tendsto F.z atTop (𝓝[F.K] y) := tendsto_nhdsWithin_iff.mpr
      ⟨ht, (eventually_ge_atTop (0 : ℝ)).mono F.mem⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨U, hU, hu⟩ := (isCompact_sphere (0 : Ambient n) 1).mem_uniformity_of_prod
      (f := fun w => iteratedFDeriv ℝ m (F.B w).s) (hreg m) hy (Metric.dist_mem_uniformity hε)
    filter_upwards [htk.eventually hU] with t htu
    intro w hw
    rw [dist_comm]
    exact hu _ htu w hw
  · rw [funext (F.values y hy)]
    exact prescribed_of_solution (φ := fun u => γ * φ u) (F.strict y hy)
      (fun u => (F.density y hy u).symm.trans (he u))
  · rw [← funext hB]
    exact prescribed_of_solution hs hsol


end ChristoffelMinkowski.Spherical
