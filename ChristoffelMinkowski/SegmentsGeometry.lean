module

public import ChristoffelMinkowski.SegmentsIntegral
public import ChristoffelMinkowski.BellmanUniform

/-!
# The difference quotient in Lemma 6.2(ii)

We integrate along the segment joining the shape operators at the two points in the chart. The derivative of the radial factor v, the difference quotient of the anisotropic term and the remainder from the change of frame enter the forcing term. All estimates are uniform for signed increments of absolute value less than 1/4.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart

open Spherical Pinching Regularity

variable {n k : ℕ} {a b : Mat n} {l L U M K C H B ε τ : ℝ} {V dV : ℝ → ℝ}

variable {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {y : Directions n} {P : Continuation.Bounds} {e : Basis n} {I J : Set ℝ} {S R : ℝ}

/-- The three summands correspond to the difference of μfv, the derivative of v and the remainder in the difference of the shape operators. -/
def forcingBound (P : Continuation.Bounds) (n : ℕ) (L M K S R : ℝ) :=
  max 0 (P.M * ((M * K + M * K) * 2) +
    K * 2 * (normBound n L * S) + M * (normBound n L * R))

theorem forcingBound_nonneg (P : Continuation.Bounds) (n : ℕ) (L M K S R : ℝ) :
    0 ≤ forcingBound P n L M K S R := le_max_left _ _

/-- All the data of the segment, including the uniform estimates on the inhomogeneous terms. -/
def Uniform.toSegment (h : Uniform k φ P W z t M K S R)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Bounds n k P.ε l L) (hI : ∀ s ∈ I, Regular W z s) (ht : t ∈ I)
    (he : Newton.Frame y.val (e y)) (i : Fin n) (h₁ : 0 < |τ|) (h₂ : |τ| < 1/4)
    (hB : forcingBound P n L M K S R ≤ B) :
    Segment (graph hI) k φ (map e) (lower P l) (upper P L) B t y i τ := by
  let x := τ • Continuation.direction i
  let a := chartShape W z t e y 0 (chartHessian W z t e y 0)
  let b := chartShape W z t e y x (chartHessian W z t e y x)
  let v := along W z t e y i
  have ha := h.geometry.center he
  have hb := chartShape_shifted h.geometry he i h₂.le
  have hv := along_smooth hd h.geometry he i
  have hs := segment_data ha.1 hb.1 hv k τ
  refine ⟨a,b,matrixSpeed k,fun s => v (s * τ),fun s => deriv v (s * τ),linearization k a b,
    chartLeading W z t e y,remainder W z t e y i τ,hs,ha.2,hb.2,fun _ _ => rfl,
    decomposition hI ht he i (abs_pos.mp h₁),?_,?_⟩
  · intro q s hq
    exact h.geometry.elliptic d he (segment_mem ha.1 hb.1 hq) q (h.geometry.factor_mem _)
  · apply le_trans _ ((le_max_right _ _).trans hB)
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul h.geometry.multiplier (h.factors.quotient_bound he i h₁)
        (abs_nonneg _) P.multiplier_nonneg
    · exact speed_integral hk hkn d ha.1 hb.1 (h.center he i) (h.shift he i h₂.le)
        (dV := fun s => deriv v (s * τ)) (fun s _ => h.factors.along_deriv he i _)
    · exact coefficient_integral d ha.1 hb.1 (h.remainder_bound he i h₁ h₂.le)
        (fun s _ => (h.factors.bound _).2) hs

theorem exists_segments (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Bounds n k P.ε l L) (C : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
      (h : ∀ t ∈ I, Regular W z t), (∀ t ∈ I, Geometry k φ P W z t) →
      UniformJets (graph h) I 2 C → ∀ {B : ℝ}, B₀ ≤ B →
      ∀ {e : Basis n}, (∀ y, Newton.Frame y.val (e y)) →
      ∀ t ∈ I, ∀ y i τ, 0 < |τ| → |τ| < 1/4 →
        Nonempty (Segment (graph h) k φ (map e) (lower P l) (upper P L) B t y i τ) := by
  obtain ⟨M,K,S,R,hg⟩ := exists_uniform hd P C
  refine ⟨_,forcingBound_nonneg P n L M K S R,?_⟩
  intro W z I h g hj B hB e he t ht y i τ h₁ h₂
  exact ⟨(hg h g hj t ht).toSegment hk hkn hd d h ht (he y) i h₁ h₂ hB⟩

end ChristoffelMinkowski.Continuation.Radial.BellmanChart
