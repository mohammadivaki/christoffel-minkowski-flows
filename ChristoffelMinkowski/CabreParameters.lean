module

public import ChristoffelMinkowski.CabreWeight

/-!
# Choice of scales and exponent for the interior estimate

The weak Harnack inequality fixes the ratio σ of the two concentric
balls and the contraction factor q. First choose a positive α with
`q < σ^α`, then θ sufficiently small that `q + (2 θ)^α < σ^α`. The step of
the centered difference on a ball of radius r is θ r.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

structure Parameters (n : ℕ) (l L β : ℝ) where
  F : Frame n l L
  p : ℝ
  C : ℝ
  ρ : ℝ
  σ : ℝ
  α : ℝ
  θ : ℝ
  dim : 0 < n
  upper : 0 < L
  harnack : Harnack n l L 0 p C ρ
  shrink : σ ∈ Ioc (0:ℝ) (1/4)
  room : 10 * √(n:ℝ) * (4*σ) ≤ 1/2
  exponent : α ∈ Ioo (0:ℝ) 1
  order : α ≤ β
  step : θ ∈ Ioc (0:ℝ) (1/2)
  small : F.ratio p C + (2*θ)^α < σ^α

private theorem scales {q σ : ℝ} (hβ : 0 < β) (hq : q < 1) (hσ : 0 < σ) :
    ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧ ∃ θ ∈ Ioc (0:ℝ) (1/2), q + (2*θ)^α < σ^α := by
  have hc : Continuous (fun x : ℝ => σ ^ x) := continuous_const.rpow continuous_id
    (fun _ => Or.inl hσ.ne')
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have h₀ : ∀ᶠ x in 𝓝[>] (0:ℝ), q < σ ^ x :=
    ((hc.tendsto 0).eventually_const_lt (by simpa using hq)).filter_mono nhdsWithin_le_nhds
  obtain ⟨α,hα,hα',hq'⟩ := (hp.and (((eventually_lt_nhds (lt_min zero_lt_one hβ)).filter_mono
    nhdsWithin_le_nhds).and h₀)).exists
  have hd : Continuous (fun x : ℝ => q + (2*x)^α) :=
    continuous_const.add ((continuous_const.mul continuous_id).rpow_const
      (fun _ => Or.inr hα.le))
  have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), q + (2*x)^α < σ^α :=
    ((hd.tendsto 0).eventually_lt_const
      (by simpa [Real.zero_rpow hα.ne'] using hq')).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ,hθ,hθ',he⟩ := (hp.and (((eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
    nhdsWithin_le_nhds).and h₁)).exists
  exact ⟨α,⟨hα,(lt_min_iff.mp hα').1⟩,(lt_min_iff.mp hα').2.le,θ,⟨hθ,hθ'.le⟩,he⟩

theorem parameters (hn : 0 < n) (hl : 0 < l) (hL : l ≤ L)
    (hβ : 0 < β) : Nonempty (Parameters n l L β) := by
  obtain ⟨F⟩ := frame hn hl hL
  obtain ⟨p,C,ρ,H⟩ := harnack hn hl hL 0
  let σ := min (1/4) (1/(80*√(n:ℝ)))
  have hs : 0 < σ := lt_min (by positivity) (by positivity)
  have he : 10 * √(n:ℝ) * (4*σ) ≤ 1/2 := by
    have hu : σ ≤ 1/(80*√(n:ℝ)) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity)).mp hu]
  obtain ⟨α,hα,hα',θ,hθ,hθ'⟩ := scales hβ (F.ratio_mem _ H.constant).2 hs
  exact ⟨F,p,C,ρ,σ,α,θ,hn,hl.trans_le hL,H,⟨hs,min_le_left _ _⟩,he,hα,hα',hθ,hθ'⟩

namespace Parameters
variable (P : Parameters n l L β)

def q := P.F.ratio P.p P.C + (2*P.θ)^P.α

theorem q_pos : 0 < P.q := add_pos (P.F.ratio_mem _ P.harnack.constant).1
  (Real.rpow_pos_of_pos (mul_pos zero_lt_two P.step.1) _)

include P in
theorem beta_pos : 0 < β := P.exponent.1.trans_le P.order

theorem scale (hr : 0 < r) :
    0 < 4*P.σ*r ∧ 4*P.σ*r ≤ r ∧ 10 * √(n:ℝ) * (4*P.σ*r) ≤ r/2 := by
  have h := P.shrink.1
  exact ⟨by positivity,mul_le_of_le_one_left hr.le (by linarith [P.shrink.2]),
    by linarith [mul_le_mul_of_nonneg_right P.room hr.le]⟩

theorem diff_step (hr : 0 < r) : 0 < P.θ*r ∧ P.θ*r ≤ r/2 :=
  ⟨mul_pos P.step.1 hr,by linarith [mul_le_mul_of_nonneg_right P.step.2 hr.le]⟩

end Parameters

end ChristoffelMinkowski.Cabre
