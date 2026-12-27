module

public import ChristoffelMinkowski.TraceControlMoment
public import ChristoffelMinkowski.TraceControlPoincare

/-!
# Control of support functions modulo translations

We subtract the average difference of the inverse Gauss maps. Each
coordinate then has zero mean. Summing the sphere Poincaré inequalities
recovers the integrated discrepancy. The first moment identity removes
the translation from the mixed term, and completing a square gives a
bound uniform in all positive dimensions.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.AFJ

open Homotopy NewtonInequality

variable {n : ℕ} {B D : WeakLimit.Support (Ambient n) n}

namespace Trace

theorem density_sum (B D : WeakLimit.Support (Ambient n) n) (u : Directions n) :
    (∑ i, density (coord i ∘ gauss B D) u) = energy B D u := by
  simp_rw [fun i => density_basis (coord i ∘ gauss B D) u (Newton.basis D u)]
  exact energy_sum B D u

def center (B D : WeakLimit.Support (Ambient n) n) :=
  average (area n) (fun u : Directions n => gauss B D u.val)

theorem centered_mean (B D : WeakLimit.Support (Ambient n) n) (i : Fin (n+1)) :
    (∫ u : Directions n, (coord i ∘ gauss B D) u.val - coord i (center B D) ∂area n) = 0 := by
  have hi : Integrable (fun u : Directions n => gauss B D u.val - center B D) (area n) :=
    ((gauss_cont B D).sub continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (∫ u : Directions n, gauss B D u.val - center B D ∂area n) = 0 :=
    integral_sub_average _ _
  have hh := (coord i).integral_comp_comm hi
  simp only [map_sub,he,map_zero] at hh
  exact hh

theorem scalar (B D : WeakLimit.Support (Ambient n) n) (i : Fin (n+1)) :
    (n:ℝ) * (∫ u : Directions n, coord i (gauss B D u.val - center B D) ^ 2 ∂area n) ≤
      ∫ u, density (coord i ∘ gauss B D) u ∂area n := by
  let f := coord i ∘ gauss B D
  have hf (u : Directions n) : ContDiffAt ℝ ∞ (fun x => f x - coord i (center B D)) u.val :=
    (coord_gauss_smooth B D i u).sub contDiffAt_const
  have hh := poincare hf (centered_mean B D i)
  simpa only [map_sub,density_sub_const,f,Function.comp_def] using hh

theorem vector (B D : WeakLimit.Support (Ambient n) n) :
    (n:ℝ) * (∫ u : Directions n, ‖gauss B D u.val - center B D‖^2 ∂area n) ≤
      ∫ u, energy B D u ∂area n := by
  have hi (i : Fin (n+1)) :
      Integrable (fun u : Directions n => coord i (gauss B D u.val - center B D) ^ 2) (area n) :=
    integrable_cont _ (((coord i).continuous.comp
      ((gauss_cont B D).sub continuous_const)).pow 2)
  have hj (i : Fin (n+1)) : Integrable (density (coord i ∘ gauss B D)) (area n) :=
    integrable_cont _ (density_cont (coord_gauss_smooth B D i))
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar B D i
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hi i),
    ← integral_finsetSum _ (fun i _ => hj i)] at hh
  simpa only [coords_sq,density_sum] using hh

theorem estimate (hn : 0 < n) (hB : B.Strict) (hD : D.Strict) :
    (∫ u, residual B D (center B D) u ^ 2 ∂area n) ≤ ∫ u, diff B D u ^ 2 ∂area n :=
  absorb hn hB hD (vector B D)

end Trace

/-- The order one curvature measure controls the support function
in L² after translation. -/
theorem trace_control {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ B D : WeakLimit.Support (Ambient n) n, B.Strict → D.Strict →
      ∃ z : Ambient n,
        (∫ u : Directions n, (B.s u.val - D.s u.val - ⟪z,u.val⟫)^2 ∂area n) ≤
          C * ∫ u, (pk 1 (B.radii u) - pk 1 (D.radii u))^2 ∂area n := by
  refine ⟨1,one_pos,fun B D hB hD => ⟨Trace.center B D,?_⟩⟩
  rw [one_mul]
  exact Trace.estimate hn hB hD

end ChristoffelMinkowski.Spherical.AFJ
