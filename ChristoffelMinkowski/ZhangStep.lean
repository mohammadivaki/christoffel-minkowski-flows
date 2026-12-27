module

public import ChristoffelMinkowski.ZhangEstimatePath
public import ChristoffelMinkowski.ZhangCorrection

/-!
# Solvability along a segment of support functions
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α C : ℝ} {f g : Ambient n → ℝ} {p q : Directions n → ℝ}

variable {A R B δ : ℝ}

/-- Divide the segment from the unit ball to f into finitely many steps.
The length of a step depends only on the common estimates. -/
theorem along_path (hα : 0 < α) (ha : α < 1) (hf : Bound α R f) (hδ : 0 < δ)
    {Q : (Ambient n → ℝ) → Prop} (h₀ : Q (fun x => ‖x‖))
    (hstep : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      Bound α δ (path f s - path f t) → Q (path f s) → Q (path f t)) :
    Q f := by
  obtain ⟨C,hC⟩ := ball_bound n hα ha
  have hd := hf.sub hC
  obtain ⟨N,hN⟩ := exists_nat_gt ((R+C)/δ)
  have hn := lt_of_le_of_lt (div_nonneg hd.nonneg hδ.le) hN
  let t (i : ℕ) := (i:ℝ)/N
  have ht (i : ℕ) (hi : i ≤ N) : t i ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn.le,(div_le_one hn).mpr (by exact_mod_cast hi)⟩
  have hh (i : ℕ) : Bound α δ (path f (t i) - path f (t (i+1))) := by
    have he : path f (t i) - path f (t (i+1)) =
        (t i - t (i+1)) • (f - (fun x : Ambient n => ‖x‖)) := by
      ext x
      simp only [path, Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    refine (hd.smul _).mono ?_
    have he' : t i - t (i+1) = -(N:ℝ)⁻¹ := by simp [t]; ring
    rw [he',norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_eq_div]
    exact (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hN).le)
  have hh' (i : ℕ) (hi : i ≤ N) : Q (path f (t i)) := by
    induction i with
    | zero => simpa [t] using h₀
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      exact hstep _ (ht i hi') _ (ht _ hi) (hh i) (ih hi')
  simpa only [t,div_self hn.ne',path_one] using hh' N le_rfl

end ChristoffelMinkowski.Zhang
