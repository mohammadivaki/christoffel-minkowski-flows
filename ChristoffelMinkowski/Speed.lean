module
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# The global term in (1.4) and the equality case of Lemma 4.1

The argument applies to a finite measure of full support on a compact space.
For the geometric flow, take spherical measure and let p be the unnormalized
elementary symmetric polynomial of the principal radii.
-/

@[expose] public section
noncomputable section
namespace ChristoffelMinkowski
open MeasureTheory

variable {X : Type*} [TopologicalSpace X]

/-- A positive continuous density. -/
structure Positive (p : X → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ u, 0 < p u

variable {p φ : X → ℝ} {k : ℕ}

theorem Positive.power (hp : Positive p) (a : ℝ) :
    Positive (fun u => p u ^ a) :=
  ⟨hp.cont.rpow_const (fun u => .inl (hp.pos u).ne'),
    fun u => Real.rpow_pos_of_pos (hp.pos u) a⟩

theorem Positive.mul (hp : Positive p) (hφ : Positive φ) :
    Positive (fun u => p u * φ u) :=
  ⟨hp.cont.mul hφ.cont, fun u => mul_pos (hp.pos u) (hφ.pos u)⟩

variable [MeasurableSpace X] (ω : Measure X)

/-- The coefficient μ in (1.4). -/
def multiplier (k : ℕ) (p φ : X → ℝ) : ℝ :=
  (∫ u, p u ^ (((k : ℝ) - 1) / k) ∂ω) /
    (∫ u, φ u ^ (-(1 : ℝ) / k) * p u ∂ω)

/-- Outward normal speed, or time derivative of the support function. -/
def speed (k : ℕ) (p φ : X → ℝ) (u : X) : ℝ :=
  multiplier ω k p φ * φ u ^ (-(1 : ℝ) / k) - p u ^ (-(1 : ℝ) / k)

/-- The integral in (4.2) with support function s and density φ. -/
def pairing (s φ : X → ℝ) : ℝ := ∫ u, s u * φ u ∂ω

/-- The derivative in (4.3) written in terms of the speed. -/
def rate (k : ℕ) (p φ : X → ℝ) : ℝ := pairing ω (speed ω k p φ) φ

theorem speed_continuous (k : ℕ) (hp : Positive p) (hφ : Positive φ) :
    Continuous (speed ω k p φ) :=
  (continuous_const.mul (hφ.power _).cont).sub (hp.power _).cont

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure ω]

theorem integrable_cont {g : X → ℝ} (hg : Continuous g) : Integrable g ω :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [Nonempty X] [ω.IsOpenPosMeasure]

theorem Positive.integral_pos (hp : Positive p) : 0 < ∫ u, p u ∂ω :=
  integral_pos_of_integrable_nonneg_ne_zero hp.cont (integrable_cont ω hp.cont)
    (fun u => (hp.pos u).le) (hp.pos (Classical.arbitrary X)).ne'

theorem multiplier_pos (k : ℕ) (hp : Positive p) (hφ : Positive φ) :
    0 < multiplier ω k p φ :=
  div_pos ((hp.power _).integral_pos ω) (((hφ.power _).mul hp).integral_pos ω)

/-- The global term cancels the first variation against p. -/
theorem balance (hk : 0 < k) (hp : Positive p) (hφ : Positive φ) :
    pairing ω (speed ω k p φ) p = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hexp : -(1 : ℝ) / k + 1 = ((k : ℝ) - 1) / k := by field_simp; ring
  have hpow (u : X) : p u ^ (-(1 : ℝ) / k) * p u = p u ^ (((k : ℝ) - 1) / k) := by
    rw [← hexp, Real.rpow_add (hp.pos u), Real.rpow_one]
  let e := -(1 : ℝ) / k
  have hd := ((hφ.power e).mul hp).integral_pos ω
  unfold pairing speed
  simp_rw [sub_mul, mul_assoc, hpow]
  rw [integral_sub ((integrable_cont ω ((hφ.power e).mul hp).cont).const_mul _)
    (integrable_cont ω (hp.power _).cont), integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hd.ne')

end ChristoffelMinkowski
