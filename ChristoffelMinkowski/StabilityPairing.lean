module

public import ChristoffelMinkowski.StabilityExcess
public import ChristoffelMinkowski.TraceControl

/-!
# The support difference modulo translations

We subtract the average of the difference of the inverse Gauss maps.
The degree two identity and the spherical Poincaré inequality bound the
resulting support difference by the difference of the traces in L².
The first moment vanishes for each area density.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Stability

open NewtonInequality

variable {n k : ℕ} {B D : WeakLimit.Support (Ambient n) n} {u : Directions n}
    {c R a b p q x y g h : ℝ}

variable {f g : Directions n → ℝ}

theorem prod_bound (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    2 * a * b * pairing (area n) f g ≤ a^2 * sq f + b^2 * sq g := by
  have hi : Integrable (fun u => f u * g u) (area n) := integrable_cont _ (hf.mul hg)
  have hj : Integrable (fun u => f u ^ 2) (area n) := integrable_cont _ (hf.pow 2)
  have hk : Integrable (fun u => g u ^ 2) (area n) := integrable_cont _ (hg.pow 2)
  have h : (∫ u, 2*a*b * (f u * g u) ∂area n) ≤
      ∫ u, a^2 * f u ^ 2 + b^2 * g u ^ 2 ∂area n := by
    refine integral_mono (hi.const_mul _) ((hj.const_mul _).add (hk.const_mul _)) fun u => ?_
    dsimp only [Pi.add_apply]
    linarith only [sq_nonneg (a*f u - b*g u)]
  rw [integral_add (hj.const_mul _) (hk.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  exact h

theorem prod_sq (hf : Continuous f) (hg : Continuous g) :
    pairing (area n) f g ^ 2 ≤ sq f * sq g := by
  let d := pairing (area n) f g
  rcases (sq_nonneg' g).eq_or_lt with he|hp
  · have hj : Integrable (fun u => g u ^ 2) (area n) := integrable_cont _ (hg.pow 2)
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hj).mp he.symm
    have hh : pairing (area n) f g = 0 := by
      unfold pairing
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with u hu
      exact mul_eq_zero_of_right _ (sq_eq_zero_iff.mp hu)
    rw [hh,←he]; simp
  · apply le_of_mul_le_mul_left _ hp
    have h := prod_bound hf hg (sq g) d
    unfold d at h
    linarith only [h]

def residual (B D : Body n) := AFJ.Trace.residual B D (AFJ.Trace.center B D)

theorem residual_cont (B D : Body n) : Continuous (residual B D) :=
  AFJ.Trace.residual_cont _ _ _

theorem residual_le (hn : 0 < n) (hB : B.Strict) (hD : D.Strict) :
    sq (residual B D) ≤ err 1 B D := by
  rw [err_symm]
  exact AFJ.Trace.estimate hn hB hD

theorem residual_integral (hk : 0 < k) {E : Body n} (hE : E.Strict) (B D : Body n) :
    pairing (area n) (residual B D) (P k E) = mixed k B E - mixed k D E := by
  let z := AFJ.Trace.center B D
  have hh (A : Body n) : Integrable (fun u => support A u * P k E u) (area n) :=
    integrable_cont _ ((support_cont A).mul (P_cont k E))
  have hl : Integrable (fun u : Directions n => ⟪z,u.val⟫ * P k E u) (area n) :=
    integrable_cont _ ((AFJ.Trace.linear_cont z).mul (P_cont k E))
  have hi : Integrable (fun u => support B u * P k E u - support D u * P k E u) (area n) :=
    (hh B).sub (hh D)
  change (∫ u : Directions n, (support B u-support D u-⟪z,u.val⟫)*P k E u ∂area n) = _
  simp only [sub_mul]
  rw [integral_sub hi hl,density_moment hk hE,sub_zero,integral_sub (hh B) (hh D)]
  rfl

theorem cross_eq (hk : 0 < k) (hB : B.Strict) (hD : D.Strict) :
    cross k B D = pairing (area n) (residual B D) (diff k B D) := by
  have hi (A : Body n) : Integrable (fun u => residual B D u * P k A u) (area n) :=
    integrable_cont _ ((residual_cont B D).mul (P_cont k A))
  have he : pairing (area n) (residual B D) (diff k B D) =
      pairing (area n) (residual B D) (P k D) - pairing (area n) (residual B D) (P k B) := by
    unfold pairing diff
    simp only [mul_sub]
    rw [integral_sub (hi D) (hi B)]
  rw [he,residual_integral hk hD,residual_integral hk hB,cross]
  ring

theorem cross_sq (hk : 0 < k) (hkn : k ≤ n) (hB : B.Strict) (hD : D.Strict) :
    cross k B D ^ 2 ≤ err 1 B D * err k B D := by
  rw [cross_eq hk hB hD]
  refine (prod_sq (residual_cont _ _) (diff_cont _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right (residual_le (hk.trans_le hkn) hB hD) (err_nonneg _ _ _)

end ChristoffelMinkowski.Spherical.Stability
