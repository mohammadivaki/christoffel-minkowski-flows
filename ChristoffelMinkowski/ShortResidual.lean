module

public import ChristoffelMinkowski.ShortOrbit

/-!
# The local equation after rotation

The multiplier depends on time alone. We fix its value while rotating
the solution in space. Uniqueness for the linear equation identifies the
rotated remainder with the response of the original linear operator.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f φ : Ambient n → ℝ}
    {D : Problem α k φ s f T c C}

theorem conjugate_speed (Q : Rotation n) (k : ℕ) (g : Ambient n → ℝ) (x : Directions n) :
    localSpeed k (conjugate Q (state g (rotatePoint Q x).val)) =
      localSpeed k (state g (rotatePoint Q x).val) := by
  change localSpeed k (conjugate Q (state g (Q x.val))) = _
  rw [conjugate_state,localSpeed,localSpeed,polynomial_state,polynomial_state,
    LabelFlow.density_rotate]
  rfl

theorem Problem.rotate_initial (D : Problem α k φ s f T c C) (Q : Rotation n)
    (h : rotate Q D.Z ∈ closedBall D.Z D.R) (x : Directions n) (t : Icc (0:ℝ) T) :
    D.P (rotate Q D.Z) (slabMk x t) = f (rotatePoint Q x).val := by
  rw [D.local_value h,rotate_slabMk,D.trace.value,space_slabMk,conjugate_speed,D.data.speed]

namespace Evolution

variable (U : Evolution D)

def remainder (U : Evolution D) (t : ℝ) (x : Ambient n) :=
  U.u t x - s x - D.increment U.Y t x

theorem remainder_zero (x : Ambient n) : U.remainder 0 x = 0 := by
  simp [remainder,U.initial,Problem.increment]

theorem remainder_spatial (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (U.remainder t) x.val :=
  ((U.spatial t x).sub (D.smooth_s x)).sub (D.increment_smooth U.Y x t)

theorem remainder_rate (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => U.remainder r x.val)
      (localSpeed k (U.Y (slabMk x t)) - f x.val) (Icc 0 T) t := by
  have ha := seed_rate (D.term.continuous U.Y U.mem) f (prescribed k φ) t x.val
  apply (((U.rate x t).sub_const (s x.val)).sub ha.hasDerivWithinAt).congr_deriv
  ring

theorem remainder_trace (x : Directions n) (t : Icc (0:ℝ) T) :
    (U.Y - D.Z - D.b U.Y) (slabMk x t) = variation (U.remainder t) x.val := by
  rw [HolderSpace.sub_apply,HolderSpace.sub_apply,U.trace,D.trace.value,space_slabMk,
    D.increment_value U.mem,state_eq,state_eq,add_sub_add_left_eq_sub]
  unfold remainder
  rw [LabelFlow.variation_sub ((U.spatial t x).sub (D.smooth_s x)) (D.increment_smooth U.Y x t),
    LabelFlow.variation_sub (U.spatial t x) (D.smooth_s x)]

theorem remainder_rotate (Q : Rotation n) (x : Directions n) (t : Icc (0:ℝ) T) :
    (rotate Q U.Y - rotate Q D.Z - rotate Q (D.b U.Y)) (slabMk x t) =
      variation (U.remainder t ∘ Q) x.val := by
  rw [← map_sub,← map_sub,rotate_slabMk,U.remainder_trace]
  exact conjugate_variation Q _ _

theorem rotate_value (Q : Rotation n) (h : rotate Q U.Y ∈ closedBall D.Z D.R)
    (x : Directions n) (t : Icc (0:ℝ) T) :
    D.P (rotate Q U.Y) (slabMk x t) = localSpeed k (U.Y (slabMk (rotatePoint Q x) t)) := by
  rw [D.local_value h,rotate_slabMk,U.trace,conjugate_speed]

theorem rotated_spatial (Q : Rotation n) (t : ℝ) (x : Directions n) :
    ContDiffAt ℝ 2 (U.remainder t ∘ Q) x.val :=
  (U.remainder_spatial t (rotatePoint Q x)).comp x.val (matrixOf Q).contDiff.contDiffAt


theorem rotated_response (Q : Rotation n) (hy : rotate Q U.Y ∈ closedBall D.Z D.R)
    (hz : rotate Q D.Z ∈ closedBall D.Z D.R) :
    let V := rotate Q U.Y - rotate Q D.Z - rotate Q (D.b U.Y)
    D.W (D.P (rotate Q U.Y) - D.P (rotate Q D.Z) - fderiv ℝ D.P D.Z V) = V := by
  intro V
  let g := D.P (rotate Q U.Y) - D.P (rotate Q D.Z) - fderiv ℝ D.P D.Z V
  let w := fun r : ℝ => U.remainder r ∘ Q
  have he (x : Directions n) (t : Icc (0:ℝ) T) :
      V (slabMk x t) = variation (w t) x.val := U.remainder_rotate Q x t
  have hc : Continuous (fun p : Directions n × Icc (0:ℝ) T => w p.2 p.1.val) := by
    apply ((V.continuous.comp continuous_slabMk).snd.fst).congr
    rintro ⟨x,t⟩
    change (V (slabMk x t)).2.1 = w t x.val
    rw [he]
    rfl
  have hr (x : Directions n) (t : Icc (0:ℝ) T) :
      HasDerivWithinAt (fun r => w r x.val)
        (angular (D.A x) (w t) x.val + g (slabMk x t)) (Icc 0 T) t := by
    apply (U.remainder_rate (rotatePoint Q x) t).congr_deriv
    unfold g
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,U.rotate_value Q hy,D.rotate_initial Q hz,
      D.angular_value V x t (U.rotated_spatial Q t x) (he x t)]
    unfold w
    ring
  have hh := LabelFlow.response_unique (w := w) (F := g) D.linearized D.symbol D.time D.solve
    (fun _ => U.remainder_zero _) (fun t x => U.rotated_spatial Q t x) hc hr
  ext1 p
  exact (by simpa only [slabMk_space_slabTime] using
    (hh p.val.space (slabTime p)).trans (he p.val.space (slabTime p)).symm)

theorem rotated_equation (Q : Rotation n) (hy : rotate Q U.Y ∈ closedBall D.Z D.R)
    (hz : rotate Q D.Z ∈ closedBall D.Z D.R) :
    Contraction.residual D.P D.Z D.W (rotate Q U.Y) =
      Contraction.residual D.P D.Z D.W (rotate Q D.Z) +
      Contraction.response D.W (fderiv ℝ D.P D.Z) (rotate Q (D.b U.Y)) := by
  rw [Contraction.residual_eq]
  have hr := U.rotated_response Q hy hz
  dsimp only at hr
  rw [hr]
  abel

end Evolution

end ChristoffelMinkowski.Short

