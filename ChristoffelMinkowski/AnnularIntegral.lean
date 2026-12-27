module

public import ChristoffelMinkowski.ParabolicSlab
public import ChristoffelMinkowski.SphereChange
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The angular integral in (6.5)

For a function constant on each ray, integration over a spherical
shell contributes a single radial factor. The same factor occurs
after integration in time.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x y : E m}

open scoped Pointwise
open Spherical Continuation Continuation.Radial

variable {n : ℕ} {a b : ℝ} {g : Directions n → ℝ}

def shell (n : ℕ) (a b : ℝ) := {x : Ambient n | ‖x‖ ∈ Ico a b}

theorem measurable_shell (n : ℕ) (a b : ℝ) : MeasurableSet (shell n a b) :=
  measurable_norm measurableSet_Ico

theorem shell_ne {x : Ambient n} (ha : 0 < a) (hx : x ∈ shell n a b) : x ≠ 0 :=
  norm_pos_iff.mp (ha.trans_le hx.1)

theorem ball_integral (g : Directions n → ℝ) (ha : 0 < a) :
    (∫ x in ball (0 : Ambient n) a \ {0}, g (directionOf x)) =
      a ^ (n+1) * ∫ x in punctured n, g (directionOf x) := by
  have he : a • punctured n = ball (0 : Ambient n) a \ {0} := by
    rw [punctured,smul_set_sdiff₀ ha.ne',smul_ball ha.ne', smul_set_singleton,smul_zero,
      Real.norm_of_nonneg ha.le,mul_one]
  have hi := Measure.setIntegral_comp_smul_of_pos volume (fun x : Ambient n => g (directionOf x))
    (punctured n) ha
  have hf : Module.finrank ℝ (Ambient n) = n+1 := by simp [Ambient]
  rw [he,hf,smul_eq_mul] at hi
  rw [← mul_inv_cancel_left₀ (pow_pos ha (n+1)).ne'
    (∫ x in ball (0 : Ambient n) a \ {0}, g (directionOf x)),← hi]
  congr 1
  apply setIntegral_congr_fun (measurable_punctured n)
  intro x hx
  have hx' : x ≠ 0 := hx.2
  change g (directionOf (a • x)) = _
  rw [show a • x = (a*‖x‖) • (directionOf x).val by rw [mul_smul,norm_smul_directionOf],
    directionOf_pos_smul (mul_pos ha (norm_pos_iff.mpr hx'))]

def shellFactor (n : ℕ) (a b : ℝ) := (b ^ (n+1) - a ^ (n+1)) / ((n+1 : ℕ) : ℝ)

theorem shellFactor_pos (n : ℕ) (ha : 0 < a) (hab : a < b) : 0 < shellFactor n a b :=
  div_pos (sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (Nat.succ_ne_zero _))) (by positivity)

theorem shell_integral (hg : Continuous g) (ha : 0 < a) (hab : a < b) :
    (∫ x in shell n a b, g (directionOf x)) = shellFactor n a b * ∫ u, g u ∂area n := by
  have he : shell n a b = (ball (0 : Ambient n) b \ {0}) \ (ball (0 : Ambient n) a \ {0}) := by
    ext x
    simp only [shell,mem_ofPred_eq,mem_Ico,Set.mem_sdiff,mem_ball,dist_zero_right,mem_singleton_iff]
    exact ⟨fun h => ⟨⟨h.2,norm_pos_iff.mp (ha.trans_le h.1)⟩,fun h' => h.1.not_gt h'.1⟩,
      fun h => ⟨le_of_not_gt fun h' => h.2 ⟨h',h.1.2⟩,h.1.1⟩⟩
  have hi : IntegrableOn (fun x : Ambient n => g (directionOf x))
      (ball 0 b \ {0}) := by
    obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    have hc : IntegrableOn (fun _ : Ambient n => K) (ball 0 b) :=
      integrableOn_const measure_ball_lt_top.ne
    exact (hc.mono_set sdiff_subset).mono'
      (hg.measurable.comp measurable_direction).aestronglyMeasurable
      (Eventually.of_forall fun x => hK _ (mem_univ _))
  have hs : ball (0 : Ambient n) a \ {0} ⊆ ball 0 b \ {0} :=
    sdiff_subset_sdiff (ball_subset_ball hab.le) Subset.rfl
  rw [he,setIntegral_sdiff (measurableSet_ball.diff (measurableSet_singleton _)) hi hs,
    ball_integral g (ha.trans hab),ball_integral g ha,angular_integral hg,shellFactor,
    show Module.finrank ℝ (Ambient n) = n+1 by simp [Ambient]]
  field_simp

end ChristoffelMinkowski.Parabolic
