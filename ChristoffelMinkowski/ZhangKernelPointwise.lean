module

public import ChristoffelMinkowski.ZhangKernelSpectrum
import Mathlib.Tactic.Linarith

/-!
# Perturbation by an element of the kernel

Concavity of the $k$th root shows that a perturbation in a direction
annihilated by the linearization cannot increase the density. A uniform
lower bound follows from continuity on the compact sphere.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Pointwise ENNReal

namespace ChristoffelMinkowski.Zhang

open Spherical Introduction ConvexBody TauCeti.PDE

variable {n k : ℕ} {f g : Ambient n → ℝ}

namespace Kernel

private theorem density_le {R S : Mat n} (hk : 0 < k) (hkn : k ≤ n)
    (hr : R.IsSymm) (hs : S.IsSymm)
    (hR : R ∈ Hessian.cone (n+1) k) (hS : S ∈ Hessian.cone (n+1) k)
    (hd : fderiv ℝ (elemSymmMatrix (N := n+1) k) R (S - R) = 0) :
    elemSymmMatrix k S ≤ elemSymmMatrix k R := by
  have hh : HasDerivAt (fun a : ℝ => elemSymmMatrix k (R + a • (S-R))) 0 0 := by
    exact HasDerivAt.congr_deriv
      (((Hessian.density_smooth k).differentiable (by simp) R).hasFDerivAt.hasLineDerivAt (S-R)) hd
  have ht : HasDerivAt (fun a : ℝ => Hessian.root k (R + a • (S-R))) 0 0 := by
    apply (hh.rpow_const (p := (k : ℝ)⁻¹) (Or.inl (by simpa using (hR k hk le_rfl).ne'))).congr_deriv
    simp
  have h : Hessian.root k S - Hessian.root k R ≤ 0 := by
    apply ge_of_tendsto (ht.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with a ha ha'
    change 0 < a at ha
    rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ ha]
    have hc := Hessian.concave hk (hkn.trans (Nat.le_succ n)) hr hs hR hS
      (θ := a) ⟨ha.le, le_of_lt ha'⟩
    rw [show (1-a) • R + a • S = R + a • (S-R) by module] at hc
    linarith
  exact (Real.rpow_le_rpow_iff (hS k hk le_rfl).le (hR k hk le_rfl).le
    (inv_pos.mpr (Nat.cast_pos.mpr hk))).mp (sub_nonpos.mp h)

theorem P_le (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f)
    (hg : Regular g) (he : ∀ u, D k f g u = 0)
    {t : ℝ} (ht : Positive (f + t • g)) (u : Directions n) :
    P k (f + t • g) u ≤ P k f u := by
  have htf := hf.add (hg.smul t)
  refine density_le hk hkn hf.symmetric htf.symmetric (in_cone hkn hf hp u)
    (in_cone hkn htf ht u) ?_
  rw [hessian_add hf (hg.smul t), hessian_smul hg, add_sub_cancel_left, map_smul]
  change t • D k f g u = 0
  rw [he, smul_zero]

theorem perturbation (hk : 0 < k) (hkn : k ≤ n) (hf : Regular f) (hp : Positive f)
    (hg : Regular g) :
    ∀ᶠ t : ℝ in 𝓝 0, Positive (f + t • g) ∧ ∀ u : Directions n,
      4 * (k : ℝ) * t * g u.val ≤ f u.val ∧ P k f u ≤ 2 * P k (f + t • g) u := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set (Directions n)),
      4 * (k : ℝ) * t * g u.val ≤ f u.val ∧ P k f u ≤ 2 * P k (f + t • g) u := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro u _
    have hf' : Continuous (fun p : ℝ × Directions n =>
        f p.2.val - 4 * (k : ℝ) * p.1 * g p.2.val) :=
      (hf.cont_value.comp continuous_snd).sub
        ((continuous_const.mul continuous_fst).mul (hg.cont_value.comp continuous_snd))
    have hP : Continuous (fun p : ℝ × Directions n =>
        2 * P k (f + p.1 • g) p.2 - P k f p.2) := by
      simp only [P, hessian_add hf (hg.smul _), hessian_smul hg]
      exact (continuous_const.mul ((Hessian.density_smooth k).continuous.comp
        ((hf.cont_matrix.comp continuous_snd).add
          (continuous_fst.smul (hg.cont_matrix.comp continuous_snd))))).sub
            ((hf.cont_P k).comp continuous_snd)
    have h₁ := (hf'.tendsto (0,u)).eventually_const_lt (u := 0) (by simpa using hp.value u)
    have h₂ := (hP.tendsto (0,u)).eventually_const_lt (u := 0) (by
      simp only [zero_smul, add_zero]
      linarith [P_pos hk hkn hf hp u])
    filter_upwards [h₁, h₂] with p h₁' h₂'
    exact ⟨(sub_pos.mp h₁').le, (sub_pos.mp h₂').le⟩
  filter_upwards [positive_near (hk.trans_le hkn) hf hp hg, he] with t ht ht'
  exact ⟨ht, fun u => ht' u (mem_univ _)⟩

end Kernel
end ChristoffelMinkowski.Zhang
