module

public import ChristoffelMinkowski.CabreImprovement

/-!
# The interior estimate for directional second derivatives

We take the least admissible weighted constant. The improvement on
every ball bounds this constant solely in terms of the ellipticity
bounds, the exponent β, the dimension and the two bounds B and K.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Cabre

open Parabolic TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {n N : ℕ} {l L K β α p C D r R s h : ℝ} {w : E n → ℝ}
    {x y v : E n} {S T : Set (E n)}

namespace Parameters

variable (P : Parameters n l L β) {a : E n} {B : ℝ}

def bound (B K : ℝ) := P.data B K / (P.σ ^ P.α - P.q)

theorem bound_nonneg (hB : 0 ≤ B) (hK : 0 ≤ K) : 0 ≤ P.bound B K :=
  div_nonneg (P.data_nonneg hB hK) (sub_pos.mpr P.small).le

theorem interior (hR : R ≤ 1) (hρ : R ≤ P.ρ)
    (hw : Supported (closedBall a R) l L K β w) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hb : Bounded (closedBall a R) B w) :
    P.F.Control w a R P.α (P.bound B K) := by
  let A := {d : ℝ | 0 ≤ d ∧ P.F.Control w a R P.α d}
  have ha : A.Nonempty := P.F.initial hw hR P.exponent
  have hn : ∀ d ∈ A, 0 ≤ d := fun _ h => h.1
  have hl := le_csInf ha hn
  have hc : P.F.Control w a R P.α (sInf A) := by
    intro x hx r hr
    have hp := Real.rpow_pos_of_pos (div_pos hr.1 (margin_pos hx)) P.α
    exact (div_le_iff₀ hp).mp (le_csInf ha (fun _ hd => (div_le_iff₀ hp).mpr
      (hd.2 x hx r hr)))
  have he : sInf A ≤ P.improve B K (sInf A) :=
    csInf_le ⟨0,hn⟩ ⟨P.improve_nonneg hB hK hl,P.improvement hR hρ hw hK hB hb hl hc⟩
  have hd : sInf A ≤ P.bound B K := by
    unfold improve at he
    rw [le_div_iff₀ (Real.rpow_pos_of_pos P.shrink.1 _)] at he
    rw [bound,q,le_div_iff₀ (sub_pos.mpr P.small)]
    unfold q at he
    linarith
  intro x hx r hr
  exact (hc x hx r hr).trans (mul_le_mul_of_nonneg_right hd
    (Real.rpow_nonneg (div_nonneg hr.1.le (margin_pos hx).le) _))

def radius (R : ℝ) := min R (min 1 P.ρ)

theorem radius_pos (hR : 0 < R) : 0 < P.radius R :=
  lt_min hR (lt_min zero_lt_one P.harnack.radius)

def constant (R B K : ℝ) := (P.bound B K + 2*B) / (P.radius R)^P.α

theorem constant_nonneg (hR : 0 < R) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    0 ≤ P.constant R B K := div_nonneg (add_nonneg (P.bound_nonneg hB hK) (by positivity))
      (Real.rpow_nonneg (P.radius_pos hR).le _)

theorem center (hR : 0 < R) (hw : Supported (closedBall a R) l L K β w)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hb : Bounded (closedBall a R) B w)
    (hy : y ∈ closedBall a R) (i : Fin P.F.N) :
    |second w (P.F.γ i) y - second w (P.F.γ i) a| ≤ P.constant R B K * dist y a ^ P.α := by
  have hr := P.radius_pos hR
  have hc := P.bound_nonneg hB hK
  by_cases he : y = a
  · subst y
    rw [sub_self,abs_zero]
    exact mul_nonneg (P.constant_nonneg hR hB hK) (Real.rpow_nonneg dist_nonneg _)
  have hd := dist_pos.mpr he
  rw [constant,div_mul_eq_mul_div,mul_div_assoc,← Real.div_rpow hd.le hr.le]
  rcases le_total (dist y a) (P.radius R) with h | h
  · have hs : closedBall a (P.radius R) ⊆ closedBall a R :=
      closedBall_subset_closedBall (min_le_left _ _)
    have ht := P.interior ((min_le_right R _).trans (min_le_left _ _))
      ((min_le_right R _).trans (min_le_right _ _)) (hw.mono hs) hK hB
      (fun z hz => hb z (hs hz))
    have hm : margin a (P.radius R) a = P.radius R := by rw [margin,dist_self,sub_zero]
    have hi := ht a (mem_ball_self hr) (dist y a) ⟨hd,h.trans_eq hm.symm⟩
    rw [margin,dist_self,sub_zero] at hi
    refine (P.F.pair (hw.mono hs) h (mem_closedBall.mpr le_rfl) (mem_closedBall_self hd.le)
      i).trans (hi.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
        (Real.rpow_nonneg (div_nonneg hd.le hr.le) _)))
  · have h₀ := hb y hy _ (P.F.unit i)
    have h₁ := hb a (mem_closedBall_self hR.le) _ (P.F.unit i)
    have h₂ := Real.one_le_rpow ((one_le_div hr).mpr h) P.exponent.1.le
    exact (show |second w (P.F.γ i) y - second w (P.F.γ i) a| ≤ P.bound B K + 2*B by
      linarith [abs_sub (second w (P.F.γ i) y) (second w (P.F.γ i) a)]).trans (le_mul_of_one_le_right (by positivity) h₂)

end Parameters

end ChristoffelMinkowski.Cabre
