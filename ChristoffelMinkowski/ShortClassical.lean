module

public import ChristoffelMinkowski.ShortProblem

/-!
# The support function equation in parabolic Hölder spaces

The fixed point specifies the value and the matrix of radii jointly.
We recover the support function from the linear Cauchy problem and verify
the equation with the quotient of integrals in (1.4).
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f φ : Ambient n → ℝ}

structure Evolution (D : Problem α k φ s f T c C) where
  Y : States n α T
  u : ℝ → Ambient n → ℝ
  near : ‖Y - D.Z‖ ≤ D.R / 4
  initial : u 0 = s
  spatial : ∀ t : ℝ, ∀ x : Directions n, ContDiffAt ℝ 2 (u t) x.val
  trace : ∀ (x : Directions n) (t : Icc (0:ℝ) T), Y (slabMk x t) = state (u t) x.val
  rate : ∀ (x : Directions n) (t : Icc (0:ℝ) T), HasDerivWithinAt (fun r => u r x.val)
    (mu k φ D.time Y t * prescribed k φ x.val + localSpeed k (Y (slabMk x t))) (Icc 0 T) t

theorem Problem.evolution (D : Problem α k φ s f T c C) : Nonempty (Evolution D) := by
  obtain ⟨Y,hy,hfix⟩ := D.frozen.exists_solution D.scales D.term.small
  have hm : Y ∈ closedBall D.Z D.R := by
    rw [mem_closedBall,dist_eq_norm]
    linarith [D.scales.Rpos]
  let g := D.P Y - D.P D.Z - fderiv ℝ D.P D.Z (Y - D.Z - D.b Y)
  obtain ⟨w,hw₀,hw,he⟩ := D.solve.solve g
  let u := fun t x => s x + D.increment Y t x + w t x
  have hs (x : Directions n) (t : ℝ) :
      ContDiffAt ℝ 2 (fun y => s y + D.increment Y t y) x.val :=
    (D.smooth_s x).add (D.increment_smooth Y x t)
  have heq : Y - D.Z - D.b Y = D.W g := by
    change Y = D.Z + D.b Y + D.W g at hfix
    exact (congrArg (fun U => U - D.Z - D.b Y) hfix).trans (by abel)
  refine ⟨⟨Y,u,hy,?_,fun t x => (hs x t).add (hw t).contDiffAt,?_,?_⟩⟩
  · funext x
    simp [u,Problem.increment,hw₀]
  · intro x t
    change Y = D.Z + D.b Y + D.W g at hfix
    rw [hfix,HolderSpace.add_apply,HolderSpace.add_apply,D.trace.value,space_slabMk,
      D.increment_value hm,(he x t).1]
    unfold u
    rw [state_add (hs x t) (hw t).contDiffAt,state_add (D.smooth_s x) (D.increment_smooth Y x t)]
  · intro x t
    have hh := D.angular_value (Y - D.Z - D.b Y) x t (hw t).contDiffAt
      (by rw [heq,(he x t).1])
    have ha := ((seed_rate (D.term.continuous Y hm) f (prescribed k φ) t x.val).const_add
      (s x.val)).hasDerivWithinAt.add (he x t).2
    apply ha.congr_deriv
    unfold g
    rw [HolderSpace.sub_apply,HolderSpace.sub_apply,D.local_value hm,D.initial_value,space_slabMk,hh]
    ring


namespace Evolution

variable {D : Problem α k φ s f T c C} (U : Evolution D)

theorem mem : U.Y ∈ closedBall D.Z D.R := by
  rw [mem_closedBall,dist_eq_norm]
  linarith [U.near,D.scales.Rpos]

theorem convex (x : Directions n) (t : Icc (0:ℝ) T) :
    0 < U.u t x.val ∧ ∀ v : Directions n, ⟪x.val,v.val⟫ = 0 →
      0 < form (U.u t) x.val v.val v.val := by
  apply support_close (D.data.positive x) (D.data.strict x)
  have hh := (U.Y - D.Z).norm_apply_le (slabMk x t)
  rw [HolderSpace.sub_apply,U.trace,D.trace.value,space_slabMk] at hh
  exact hh.trans_lt (by linarith [D.radius,D.pos,U.near])

theorem density_pos (x : Directions n) (t : Icc (0:ℝ) T) : 0 < density k (U.u t) x := by
  have hh := (D.inside_of_mem U.mem (slabMk x t)).2
  rw [U.trace,polynomial_state] at hh
  exact (half_pos D.density).trans_le hh

theorem mu_eq (t : Icc (0:ℝ) T) :
    mu k φ D.time U.Y t = multiplier (area n) k (density k (U.u t)) (fun v => φ v.val) := by
  unfold mu coefficient timeProfile
  rw [projIcc_of_mem _ t.property]
  simp_rw [U.trace,polynomial_state]

theorem equation (x : Directions n) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (fun r => U.u r x.val)
      (multiplier (area n) k (density k (U.u t)) (fun v => φ v.val) *
        φ x.val ^ (-(1:ℝ) / k) - density k (U.u t) x ^ (-(1:ℝ) / k)) (Icc 0 T) t := by
  apply (U.rate x t).congr_deriv
  rw [U.mu_eq,U.trace,localSpeed,polynomial_state,sub_eq_add_neg]
  rfl

end Evolution

end ChristoffelMinkowski.Short

