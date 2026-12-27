module

public import ChristoffelMinkowski.CabreDifference
public import ChristoffelMinkowski.CabreHarnack

/-!
# A common point for the directional upper bounds

The error in replacing a derivative by a second difference is controlled
by the oscillation of the Hessian on balls of radius h. We absorb this
error after choosing the exponent and then the ratio of the two radii.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

variable {ρ ε : ℝ} (F : Frame n l L)

def test (w : E n → ℝ) (x : E n) (R h : ℝ) (v y : E n) (_t : ℝ) :=
  high w x R v - Cabre.difference w v h y

theorem Supported.super (hw : Supported (closedBall x R) l L K β w)
    (hK : 0 ≤ K) (hβ : 0 < β) (hh : 0 < h) (hhR : h ≤ R/2)
    (hr : 10 * √(n:ℝ) * r ≤ R/2) (hv : ‖v‖ = 1) :
    Super (parabolicCylinder n L x 0 r) l L 0 (2*K*R^β/h^2) (test w x R h v) := by
  have hm (z) (hz : z ∈ parabolicCylinder n L x 0 r) : z.1 ∈ closedBall x (R/2) :=
    closedBall_subset_closedBall hr ((mem_parabolicCylinder.mp hz).1)
  constructor
  · intro z hz
    have hc := (hw.difference (hm z hz) hv hh hhR hK hβ).1
    exact contDiffAt_const.sub (hc.comp z contDiffAt_fst)
  · intro z hz
    obtain ⟨y,hy,_,he⟩ := hw.intermediate (hm z hz) hv hh hhR
    exact sub_nonneg.mpr (he.trans_le (hw.range le_rfl hy v).2)
  · intro z hz
    obtain ⟨A,hA,hv'⟩ := (hw.difference (hm z hz) hv hh hhR hK hβ).2
    refine ⟨A,0,hA,?_⟩
    change _ ≤ operator A 0 (fun y _ => high w x R v - Cabre.difference w v h y) z.1 z.2
    rw [operator_const_sub (w := fun y _ => Cabre.difference w v h y)]
    simpa only [operator,inner_zero_left,deriv_const',sub_zero,zero_sub,neg_neg] using hv'

def Frame.Approx (w : E n → ℝ) (x : E n) (R h ε : ℝ) :=
  ∀ i : Fin F.N, ∀ y ∈ closedBall x (R/2), ∀ z ∈ closedBall y h,
    |second w (F.γ i) y - second w (F.γ i) z| ≤ ε

theorem Frame.test_le (hw : Supported (closedBall x R) l L K β w)
    (hh : 0 < h) (hhR : h ≤ R/2) (ha : F.Approx w x R h ε)
    (hy : y ∈ closedBall x (R/2)) (i : Fin F.N) (t : ℝ) :
    |test w x R h (F.γ i) y t - (high w x R (F.γ i) - second w (F.γ i) y)| ≤ ε := by
  obtain ⟨z,_,hz,he⟩ := hw.intermediate hy (F.unit i) hh hhR
  rw [test,he,sub_sub_sub_cancel_left]
  exact ha i y hy z hz

theorem Frame.common (hn : 0 < n) (hL : 0 < L)
    (H : Harnack n l L 0 p C ρ) (hr : 0 < r) (hrρ : r ≤ ρ)
    (hrR : r ≤ R) (hQ : 10 * √(n:ℝ) * r ≤ R/2)
    (hw : Supported (closedBall x R) l L K β w) (hK : 0 ≤ K) (hβ : 0 < β)
    (hh : 0 < h) (hhR : h ≤ R/2) (hε : 0 ≤ ε) (ha : F.Approx w x R h ε) :
    ∃ z ∈ closedBall x (R/2), ∀ i : Fin F.N,
      high w x R (F.γ i) - second w (F.γ i) z ≤
        multiplicity F.N p C * (F.gap w x R (r/4) + ε + r^2*(2*K*R^β/h^2)) + ε := by
  have hR : 0 < R := hr.trans_le hrR
  have hr' : r/4 ≤ R := by linarith
  have hg := F.gap_nonneg hw (by positivity) hr'
  let g (i : Fin F.N) := test w x R h (F.γ i)
  have ht (i : Fin F.N) : ∃ z ∈ parabolicTopCylinder n L x 0 r,
      g i z.1 z.2 + r^2*(2*K*R^β/h^2) ≤ F.gap w x R (r/4) + ε + r^2*(2*K*R^β/h^2) := by
    obtain ⟨y,hy,he⟩ := hw.high_eq (by positivity) hr' (F.γ i)
    have h₀ := parabolicTimeScale_pos hn hL
    have hy' : y ∈ closedBall x (R/2) :=
      closedBall_subset_closedBall (by linarith : r/4 ≤ R/2) hy
    refine ⟨(y,0),?_,add_le_add_left ?_ _⟩
    · rw [mem_parabolicTopCylinder]
      exact ⟨hy,sub_le_self _ (by positivity),le_rfl⟩
    · have h₁ := (abs_le.mp (F.test_le hw hh hhR ha hy' i 0)).2
      have h₂ := F.high_sub_le hw (by positivity) hr' i
      rw [he] at h₂
      change test w x R h (F.γ i) y 0 ≤ _
      linarith
  obtain ⟨z,hz,hz'⟩ := simultaneous hn hL H hr hrρ (by positivity) (by positivity)
    (g := g) (fun i => hw.super hK hβ hh hhR hQ (F.unit i)) ht
  have h₃ : z.1 ∈ closedBall x (R/2) :=
    closedBall_subset_closedBall hQ ((mem_parabolicCylinder.mp hz).1)
  refine ⟨z.1,h₃,fun i => ?_⟩
  have h₄ := (abs_le.mp (F.test_le hw hh hhR ha h₃ i z.2)).1
  have h₅ := hz' i
  unfold g at h₅
  linarith only [h₄,h₅]

end ChristoffelMinkowski.Cabre
