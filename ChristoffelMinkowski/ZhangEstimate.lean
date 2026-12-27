module

public import ChristoffelMinkowski.ZhangEstimateSequence
public import ChristoffelMinkowski.ZhangCompact

/-!
# A uniform inverse estimate along the segment of supports

The Schauder estimate is uniform along the segment. To remove the
supremum of the solution from the right side, normalize a hypothetical
sequence of counterexamples and pass to a limit. The limit has norm one
and belongs to the kernel at a member of the segment, which is impossible.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Zhang

open Spherical TauCeti.PDE

variable {n k : ℕ} {α R : ℝ} {f : Ambient n → ℝ}

theorem uniform_sup (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hp : Positive f) :
    ∃ m > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ {g : Ambient n → ℝ} {B : ℝ},
      Regular g → Control α B (D k (path f t) g) →
      ∀ u : Directions n, ‖g u.val‖ ≤ m*B := by
  by_contra! hbad
  obtain ⟨C,s,G,hs,hG,hx,hd⟩ := InverseEstimate.sequence hk hkn hα ha hf hp hbad
  obtain ⟨g,σ,hσ,hg,hlim,hm⟩ := bound_subseq hα hG
  have he := InverseEstimate.limit_zero hk hkn hf.toRegular hp hs hd hσ hg.toRegular hm
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformly_iff.mp hlim 1 one_pos).exists
  obtain ⟨u,hu⟩ := hx (σ i)
  simpa [he,hu] using hi u

/-- The Hölder estimate for the inverse of the linearization, uniform from
the unit ball to the prescribed positive support. -/
theorem uniform_inverse (hk : 0 < k) (hkn : k ≤ n) (hα : 0 < α) (ha : α < 1)
    (hf : Bound α R f) (hp : Positive f) :
    ∃ U > (0:ℝ), ∀ t ∈ Icc (0:ℝ) 1, ∀ {g : Ambient n → ℝ} {B : ℝ},
      Regular g → Control α B (D k (path f t) g) → Bound α (U*B) g := by
  obtain ⟨m,hm,hv⟩ := uniform_sup hk hkn hα ha hf hp
  obtain ⟨C,hC,h⟩ := path_schauder hk hkn hα ha hf hp
  refine ⟨C * max 1 m,by positivity,?_⟩
  intro t ht g B hg hd
  rw [mul_assoc]
  exact h t ht hg (fun u => (hv t ht hg hd u).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hd.nonneg))
    (hd.mono (le_mul_of_one_le_left hd.nonneg (le_max_left _ _)))

end ChristoffelMinkowski.Zhang
