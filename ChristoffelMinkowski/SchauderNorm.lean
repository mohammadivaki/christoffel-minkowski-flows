/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in Vendor/PaperLib/LICENSE.
Authors: The PaperLib contributors
Adapted here from PaperLib.Analysis.PDE.EvansKrylov.SchauderStep.
The changes separate the linear estimate from differentiation of
the equation and allow a time-dependent Hölder multiplier.
-/
module

public import ChristoffelMinkowski.SchauderSpatial
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# Norms of the spatial derivatives

Expand the multilinear map in the fixed ambient basis. The
expansion contains only spatial directions.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ}

variable {Ω K : Set (Jets n)} {k j : ℕ} {u : Scalar n} {z : Space n × ℝ} {c : ℝ}
    {G : Jets n → ℝ} {R : Expression n}
variable {β D C C' τ l₀ L₀ s a T : ℝ} {μ : ℝ → ℝ} {S : Region n} {U W W' : Set (Space n)}

private theorem ofFn {m : ℕ} (h : ContDiffAt ℝ (m : ℕ) (uncurry u) z) (l : Fin m → Fin n) :
    partials (List.ofFn l) u z =
      iteratedFDeriv ℝ m (fun x => u x z.2) z.1 (fun k => eVec (l k)) := by
  induction m generalizing z with
  | zero => simp [partials,spatial,iteratedFDeriv_zero_apply,Function.uncurry]
  | succ m ih =>
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Space n) ℝ
      (fun k => eVec (l k.succ))
    let l' := List.ofFn fun i : Fin m => l i.succ
    have hh : (fun x => partials l' u (x,z.2)) =ᶠ[𝓝 z.1]
        ev ∘ iteratedFDeriv ℝ m (fun x => u x z.2) := by
      have ht : Tendsto (fun x => (x,z.2)) (𝓝 z.1) (𝓝 z) :=
        (continuous_id.prodMk continuous_const).continuousAt
      filter_upwards [ht.eventually (h.eventually (by simp))] with x hx
      exact ih (hx.of_le (by norm_cast; omega)) (fun k => l k.succ)
    have h₀ : ContDiffAt ℝ ((m+1 : ℕ) : WithTop ℕ∞) (fun x => u x z.2) z.1 :=
      h.comp (f := fun x => (x,z.2)) _ (contDiffAt_id.prodMk contDiffAt_const)
    have hd := (h₀.iteratedFDeriv_right (i := m) (m := (1 : ℕ))
      (by norm_cast; omega)).differentiableAt one_ne_zero
    have hr : ContDiffAt ℝ (1:ℕ) (partials l' u) z :=
      parDeriv_contDiffAt_nat (l := spatial l') (by simpa [spatial,l',Nat.add_comm] using h)
    have he := hasFDerivAt_slice_fst (hr.differentiableAt one_ne_zero)
    rw [List.ofFn_succ]
    change fderiv ℝ (partials l' u) z (eVec (l 0),0) = _
    have ht := DFunLike.congr_fun he.fderiv (eVec (l 0))
    rw [hh.fderiv_eq,(ev.hasFDerivAt.comp z.1 hd.hasFDerivAt).fderiv] at ht
    apply ht.symm.trans
    simp only [ContinuousLinearMap.comp_apply,ev,ContinuousMultilinearMap.apply_apply,
      iteratedFDeriv_succ_apply_left]
    rfl

theorem Bounds.norm (hb : Bounds k β C S u) (hC : 0 ≤ C)
    (hz : z ∈ S) (hu : ContDiffAt ℝ ∞ (uncurry u) z) {m : ℕ} (hm : m ≤ k) :
    ‖iteratedFDeriv ℝ m (fun x => u x z.2) z.1‖ ≤ (n:ℝ) ^ m * C := by
  let M := iteratedFDeriv ℝ m (fun x => u x z.2) z.1
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hsum : M v = ∑ l : Fin m → Fin n, (∏ k, v k (l k)) * M (fun k => eVec (l k)) := by
    conv_lhs => rw [show v = fun k => ∑ i : Fin n, v k i • eVec i from
      funext fun k => euclideanSpace_decomp (v k)]
    rw [ContinuousMultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun l _ => by rw [M.map_smul_univ,smul_eq_mul]
  rw [hsum,Real.norm_eq_abs]
  calc
    _ ≤ ∑ l : Fin m → Fin n, |(∏ k, v k (l k)) * M (fun k => eVec (l k))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m → Fin n, (∏ k, ‖v k‖) * C := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [abs_mul,Finset.abs_prod]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      · gcongr with i
        exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (v i) _)
      · unfold M
        rw [← ofFn (hu.of_le (by simp)) l]
        exact (hb _ (by simpa using hm)).1 z hz
    _ = _ := by simp; ring

end ChristoffelMinkowski.SpatialSchauder
