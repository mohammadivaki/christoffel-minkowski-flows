module

public import ChristoffelMinkowski.ParabolicOscillation

/-!
# Iteration of the oscillation estimate

We fix the center of the backward cylinder throughout the iteration.
The exponent depends only on the ratio of the radii and the contraction.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

theorem small_exponent {θ η : ℝ} (hθ : 0 < θ) (hη : η < 1) :
    ∃ α ∈ Ioo (0:ℝ) 1, η < θ ^ α := by
  have hc : Continuous (fun x : ℝ => θ ^ x) := continuous_const.rpow continuous_id
    (fun _ => Or.inl hθ.ne')
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), η < θ ^ x :=
    ((hc.tendsto 0).eventually_const_lt (by simpa using hη)).filter_mono nhdsWithin_le_nhds
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hx''⟩ := (h.and (hs.and
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨x,⟨hx',hx''⟩,hx⟩

theorem iterate_decay {θ η α R D U : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (hη : 0 < η) (hα : α ∈ Ioo (0:ℝ) 1) (hgap : η < θ ^ α)
    (hR : R ∈ Ioc (0:ℝ) 1) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : ℝ → ℝ, f R ≤ U →
      (∀ r ∈ Ioc (0:ℝ) R, f (θ * r) ≤ η * f r + r ^ 2 * D) →
      ∀ d ∈ Ioc (0:ℝ) R, ∃ s ∈ Icc d R, f s ≤ K * d ^ α := by
  let C := max (U / R ^ α) (D / (θ ^ α - η))
  have hr := hR.1
  have ht := hθ.1
  have hC : 0 ≤ C := le_max_of_le_left (by positivity)
  have hc : D ≤ C * (θ ^ α - η) := (div_le_iff₀ (sub_pos.mpr hgap)).mp (le_max_right _ _)
  have hbase : U ≤ C * R ^ α := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  refine ⟨C / θ ^ α,by positivity,fun f hf hs d hd => ?_⟩
  let s := fun i : ℕ => θ ^ i * R
  have hb (i : ℕ) : s i ∈ Ioc (0:ℝ) R :=
    ⟨mul_pos (pow_pos ht _) hr, mul_le_of_le_one_left hr.le (pow_le_one₀ ht.le hθ.2.le)⟩
  have hstep (i) : s (i + 1) = θ * s i := by simp [s,pow_succ',mul_assoc]
  have hi (i : ℕ) : f (s i) ≤ C * (s i) ^ α := by
    induction i with
    | zero => simpa [s] using hf.trans hbase
    | succ i ih =>
      have hw : (s i) ^ 2 ≤ (s i) ^ α := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (hb i).1 ((hb i).2.trans hR.2)
          (hα.2.trans_le (by norm_num)).le
      rw [hstep,Real.mul_rpow ht.le (hb i).1.le]
      refine (hs _ (hb i)).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hη.le)
        (mul_le_mul hw hc hD (Real.rpow_nonneg (hb i).1.le α))).trans_eq ?_)
      ring
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hd.1 hr)
    ((div_le_one hr).mpr hd.2) ht hθ.2
  have h₃ : θ * s i < d := (hstep i).symm.trans_lt ((lt_div_iff₀ hr).mp h₁)
  refine ⟨s i,⟨(div_le_iff₀ hr).mp h₂,(hb i).2⟩,(hi i).trans ?_⟩
  have h₄ := Real.rpow_le_rpow (mul_nonneg ht.le (hb i).1.le) h₃.le hα.1.le
  rw [Real.mul_rpow ht.le (hb i).1.le] at h₄
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring : C * s i ^ α * θ ^ α = C * (θ ^ α * s i ^ α)))
    (mul_le_mul_of_nonneg_left h₄ hC)

end ChristoffelMinkowski.Parabolic
