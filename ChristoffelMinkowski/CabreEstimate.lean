module

public import ChristoffelMinkowski.CabreRecovery

/-!
# The spatial Caffarelli–Cabré estimate for (6.4)

Only the supporting inequalities on the Hessians of the solution
enter the proof. The exponent is common to all the balls. The
constant is uniform for fixed radius and fixed bounds B and K.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

variable {a : E n} {B : ℝ}

/-- Spatial Hölder estimate at the center of a closed ball of radius R. -/
theorem estimate (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L) (hβ : 0 < β) :
    ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧
    ∀ R > 0, ∀ B ≥ 0, ∀ K ≥ 0, ∃ D : ℝ, 0 ≤ D ∧
    ∀ {a : E n} {w : E n → ℝ}, Supported (closedBall a R) l L K β w →
      Bounded (closedBall a R) B w → ∀ y ∈ closedBall a R,
        ‖fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) a‖ ≤ D * dist y a ^ α := by
  obtain ⟨P⟩ := parameters hn hl hL hβ
  obtain ⟨A,hA,hf⟩ := P.F.reconstruct
  refine ⟨P.α,P.exponent,P.order,?_⟩
  intro R hR B hB K hK
  have hc := P.constant_nonneg hR hB hK
  refine ⟨A * P.constant R B K,mul_nonneg hA hc,?_⟩
  intro a w hw hb y hy
  rw [mul_assoc]
  exact hf (hw.twice (mem_closedBall_self hR.le)) (hw.twice hy)
    (mul_nonneg hc (Real.rpow_nonneg dist_nonneg _)) (P.center hR hw hK hB hb hy)

theorem iterated_dist (w : E n → ℝ) (x y : E n) :
    dist (iteratedFDeriv ℝ 2 w y) (iteratedFDeriv ℝ 2 w x) =
      ‖fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) x‖ := by
  have he {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E n → G) (m : ℕ) :
      dist (iteratedFDeriv ℝ (m+1) f y) (iteratedFDeriv ℝ (m+1) f x) =
      dist (iteratedFDeriv ℝ m (fderiv ℝ f) y) (iteratedFDeriv ℝ m (fderiv ℝ f) x) := by
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    exact (continuousMultilinearCurryRightEquiv' ℝ m (E n) G).symm.isometry.dist_eq _ _
  rw [he w 1,he _ 0]
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,
    ← map_sub,LinearIsometryEquiv.norm_map]

/-- The estimate in the norm of the second spatial derivative used in Lemma 6.2. -/
theorem spatial (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L) (hβ : 0 < β) :
    ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧
    ∀ R > 0, ∀ B ≥ 0, ∀ K ≥ 0, ∃ D : ℝ, 0 ≤ D ∧
    ∀ {a : E n} {w : E n → ℝ}, Supported (closedBall a R) l L K β w →
      (∀ y ∈ closedBall a R, ‖iteratedFDeriv ℝ 2 w y‖ ≤ B) → ∀ y ∈ closedBall a R,
        dist (iteratedFDeriv ℝ 2 w y) (iteratedFDeriv ℝ 2 w a) ≤ D * dist y a ^ α := by
  obtain ⟨α,hα,hα',he⟩ := estimate hn hl hL hβ
  refine ⟨α,hα,hα',?_⟩
  intro R hR B hB K hK
  obtain ⟨D,hD,hh⟩ := he R hR B hB K hK
  refine ⟨D,hD,?_⟩
  intro a w hw hb y hy
  rw [iterated_dist]
  apply hh hw _ y hy
  apply bounded_of_norm
  intro z hz
  have hb' := hb z hz
  rwa [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hb'

end ChristoffelMinkowski.Cabre
