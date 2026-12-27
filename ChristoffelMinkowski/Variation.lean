module

public import ChristoffelMinkowski.Andrews
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# First variations in Lemma 4.1

The normed space E models support functions with enough derivatives to evaluate
the area density P. The map S takes a support function to its values in C(X, ℝ).
The symmetry of the linearization is the geometric integration by parts input.
We derive Euler's identity by differentiation along dilations.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski
open MeasureTheory Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] (ω : Measure X) [IsFiniteMeasure ω]

/-- Integration in the uniform norm. -/
def integrate : C(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ u, f u ∂ω
      map_add' := fun f g => integral_add (integrable_cont ω f.continuous)
        (integrable_cont ω g.continuous)
      map_smul' := fun a f => integral_const_mul a (fun u => f u) }
    (ω.real univ) (by
      intro f
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const
        (Eventually.of_forall fun u => f.norm_coe_le_norm u))

theorem pairing_deriv {f g : ℝ → C(X, ℝ)} {v w : C(X, ℝ)} {t : ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t) :
    HasDerivAt (fun r => pairing ω (f r) (g r))
      (pairing ω v (g t) + pairing ω (f t) w) t := by
  have h := (integrate ω).hasFDerivAt.comp_hasDerivAt t (hf.mul hg)
  rw [map_add] at h
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {S : E →L[ℝ] C(X, ℝ)} {P : E → C(X, ℝ)} {k : ℕ}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- The linearization of a homogeneous area density in the radial direction. -/
theorem euler_density {x : E} {L : E →L[ℝ] C(X, ℝ)}
    (hL : HasFDerivAt P L x)
    (hscale : ∀ a : ℝ, 0 < a → P (a • x) = a ^ k • P x) :
    L x = (k : ℝ) • P x := by
  have hu : HasDerivAt (fun a : ℝ => a • x) x 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have hL' : HasFDerivAt P L ((1 : ℝ) • x) := by simpa
  have h₁ := hL'.comp_hasDerivAt 1 hu
  have h₂ : HasDerivAt (fun a : ℝ => a ^ k • P x) ((k : ℝ) • P x) 1 := by
    simpa using ((hasDerivAt_id' (1 : ℝ)).pow k).smul_const (P x)
  exact (h₁.congr_of_eventuallyEq
    ((lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).mono fun a ha =>
      (hscale a ha).symm)).unique h₂

/-- Symmetry of the first variation. In the geometric application this follows
from the divergence-free Newton tensor on the sphere. -/
def SymmetricVariation (S : E →L[ℝ] C(X, ℝ)) (L : E →L[ℝ] C(X, ℝ)) : Prop :=
  ∀ y z : E, pairing ω (S y) (L z) = pairing ω (S z) (L y)

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure ω] in
theorem pairing_scale (s p : X → ℝ) (a : ℝ) :
    pairing ω s (fun u => a * p u) = a * pairing ω s p := by
  unfold pairing
  simp_rw [mul_left_comm (s _) a]
  rw [integral_const_mul]

theorem mixed_first_variation {x : ℝ → E} {t : ℝ} {v : E} {L : E →L[ℝ] C(X, ℝ)}
    (hx : HasDerivAt x v t) (hL : HasFDerivAt P L (x t))
    (hscale : ∀ a : ℝ, 0 < a → P (a • x t) = a ^ k • P (x t))
    (hsym : SymmetricVariation ω S L) :
    HasDerivAt (fun r => pairing ω (S (x r)) (P (x r)))
      (((k : ℝ) + 1) * pairing ω (S v) (P (x t))) t := by
  have h := pairing_deriv ω (S.hasFDerivAt.comp_hasDerivAt t hx)
    (hL.comp_hasDerivAt t hx)
  simp only [Function.comp_apply] at h
  rw [hsym (x t) v, euler_density hL hscale] at h
  have he : pairing ω (S v) ((k : ℝ) • P (x t) : C(X, ℝ)) =
      (k : ℝ) * pairing ω (S v) (P (x t)) := pairing_scale ω _ _ _
  rw [he, add_comm, ← add_one_mul] at h
  exact h

variable {ω} {φ : X → ℝ} {x : ℝ → E} {t : ℝ}

/-- The pointwise hypotheses on the support function path in (1.4).
The linearization acts on the support function space, before integration. -/
structure FlowAt (ω : Measure X) (k : ℕ) (φ : X → ℝ) (S : E →L[ℝ] C(X, ℝ))
    (P : E → C(X, ℝ)) (x : ℝ → E) (t : ℝ) : Prop where
  positive : Positive (P (x t))
  motion : ∃ v, HasDerivAt x v t ∧ ∀ u, S v u = speed ω k (P (x t)) φ u
  scale : ∀ a : ℝ, 0 < a → P (a • x t) = a ^ k • P (x t)
  linearization : ∃ L, HasFDerivAt P L (x t) ∧ SymmetricVariation ω S L

theorem FlowAt.energy_deriv (h : FlowAt ω k φ S P x t) (hφ : Positive φ) :
    HasDerivAt (fun r => pairing ω (S (x r)) φ) (rate ω k (P (x t)) φ) t := by
  obtain ⟨v, hv, he⟩ := h.motion
  have hd := pairing_deriv ω (S.hasFDerivAt.comp_hasDerivAt t hv)
    (hasDerivAt_const t (⟨φ, hφ.cont⟩ : C(X, ℝ)))
  have hz : pairing ω (S (x t)) (0 : C(X, ℝ)) = 0 := by simp [pairing]
  simp only [Function.comp_apply, hz, add_zero, funext he] at hd
  exact hd

variable [Nonempty X] [ω.IsOpenPosMeasure]

/-- Conservation, monotonicity and equality in Lemma 4.1. -/
theorem lemma_4_1 (hk : 0 < k) (hφ : Positive φ) (h : FlowAt ω k φ S P x t) :
    HasDerivAt (fun r => pairing ω (S (x r)) (P (x r))) 0 t ∧
    HasDerivAt (fun r => pairing ω (S (x r)) φ) (rate ω k (P (x t)) φ) t ∧
    rate ω k (P (x t)) φ ≤ 0 ∧
    (rate ω k (P (x t)) φ = 0 ↔ ∃ γ : ℝ, 0 < γ ∧ ∀ u, P (x t) u = γ * φ u) := by
  refine ⟨?_, h.energy_deriv hφ, Andrews.rate_and_equality ω hk h.positive hφ⟩
  obtain ⟨v, hv, he⟩ := h.motion
  obtain ⟨L, hL, hsym⟩ := h.linearization
  have hd := mixed_first_variation ω hv hL h.scale hsym
  rw [funext he, balance ω hk h.positive hφ, mul_zero] at hd
  exact hd

end ChristoffelMinkowski
