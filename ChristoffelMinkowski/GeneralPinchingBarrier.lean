module

public import ChristoffelMinkowski.PinchingTest
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The moving barrier in Remark 3.2

At a first contact time $t$ let $\varepsilon$ denote the current pinching
constant. At earlier times $s$ the test tensor is
$h-(\varepsilon+\delta(t-s))Hg$. Differentiating it on a fixed coordinate
vector contributes $\delta H$ to the left side of the contact inequality.
The spatial tests are those of Proposition 3.1.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε δ : ℝ} {x : X} {i : Fin n}

/-- At time $t$ the coefficient equals $\varepsilon$, and its time
derivative is $-\delta$. -/
structure MovingNull (A : ℝ → X → Frame n) (ε δ t : ℝ) (x : X) (i : Fin n) : Prop where
  null : (A t x).S ε i = 0
  nonneg : ∀ y j, 0 ≤ (A t y).S ε j
  past : ∀ s ∈ Ico 0 t, ∀ y j, 0 < (A s y).S (ε + δ * (t-s)) j

theorem MovingNull.fixed (h : MovingNull A ε δ t x i) (hδ : 0 ≤ δ)
    (hH : ∀ s ∈ Ico 0 t, ∀ y, 0 ≤ (A s y).H) : FirstNull A ε t x i := by
  refine ⟨h.null, h.nonneg, fun s hs y j => (h.past s hs y j).trans_le ?_⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hδ (sub_nonneg.mpr hs.2.le))) (hH s hs y)) _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Normal (A t x) E} {C : Covariant (A t x)}

namespace TemporalCurve

variable (G : TemporalCurve A t x N)

/-- The time derivative of the moving tensor on the $i$-th coordinate
vector. The frame stays fixed in the parameter space. -/
theorem derivative_moving (ε δ : ℝ) (i : Fin n) :
    HasDerivAt (fun s => G.value (ε + δ * (t-s)) i s)
      (G.dt i i + 2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i * (A t x).κ i -
      ε * (∑ j, G.dt j j) -
      ε * (A t x).H * (2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i) +
      δ * (A t x).H) t := by
  have hm := N.metric G.initial G.velocity
  have h₁ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (G.differential i j).mul (hm i j)
  have h₂ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => G.differential j j
  have hε := (((hasDerivAt_id' t).const_sub t).const_mul δ).const_add ε
  apply (h₁.sub ((hε.mul h₂).mul (hm i i))).congr_deriv
  simp only [Pi.mul_apply, G.initial, N.orthogonal, G.principal, h, ite_true, mul_ite, mul_zero, mul_one,
    sum_add_distrib, sum_ite_eq, Finset.mem_univ, Frame.H]
  ring

theorem moving_null (ht : 0 < t) (hn : MovingNull A ε δ t x i) :
    G.dt i i + 2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i * (A t x).κ i -
      ε * (∑ j, G.dt j j) -
      ε * (A t x).H * (2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i) +
      δ * (A t x).H ≤ 0 := by
  apply le_of_tendsto
    ((G.derivative_moving ε δ i).tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ico_mem_nhdsLT ht, G.spectral.filter_mono nhdsWithin_le_nhds] with s hs hh
  rw [slope_def_field, G.at_time, sub_self, mul_zero, add_zero, hn.null, sub_zero]
  apply div_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hs.2.le)
  obtain ⟨v, h₁, h₂⟩ := hh.2 i
  rw [value, hh.1, h₁, h₂, mul_sum, ← sum_sub_distrib]
  exact sum_nonneg fun j _ => by
    rw [← sub_mul]
    exact mul_nonneg (hn.past s hs x j).le (sq_nonneg _)

end TemporalCurve

/-- The perturbed tensor maximum principle at first contact, before
taking the supremum over the matrices $\Gamma$ of (3.1). -/
theorem moving_null_test (G : TemporalCurve A t x N) (D : ∀ l, SpatialCurve A t x C l)
    (hell : ∀ l, 0 ≤ (A t x).dF l) (ht : 0 < t) (hn : MovingNull A ε δ t x i)
    (hδ : 0 ≤ δ) (hH : ∀ s ∈ Ico 0 t, ∀ y, 0 ≤ (A s y).H) :
    (∀ m, (A t x).T i i m = ε * (∑ j, (A t x).T j j m)) ∧ ∀ Γ,
      pinchingL C G.dt ε i + 2 * (A t x).correction ε i Γ + δ * (A t x).H ≤ 0 := by
  have h₀ := hn.fixed hδ hH
  refine ⟨fun m => ((D m).first_null h₀ 0).1, fun Γ => ?_⟩
  have hsum : 2 * (A t x).correction ε i Γ ≤ ∑ l, (A t x).dF l *
      (C.d₂ i i l l - ε * ∑ j, C.d₂ j j l l) := by
    rw [Frame.correction, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((D l).first_null h₀ (Γ l)).2 (hell l)
  rw [pinchingL, L]
  linarith only [hsum, G.moving_null ht hn]

end ChristoffelMinkowski.Pinching

