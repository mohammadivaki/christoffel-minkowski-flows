module

public import ChristoffelMinkowski.LabelFlowUnique
public import ChristoffelMinkowski.LabelFlowRotation

/-!
# Identification of the linear response

Two solutions of the frozen linear equation with the same forcing and
the same initial trace agree on the sphere. Their extensions can differ
away from the sphere. The tangential forms still coincide.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.LabelFlow
open Spherical Spherical.Newton Homotopy Short


open TauCeti TauCeti.ParabolicSpaceTime

variable {n k : ℕ} {u : Directions n} {s f g : Ambient n → ℝ}
    {A : Directions n → Short.Array n} {α : ℝ≥0} {l M T : ℝ} {w : ℝ → Ambient n → ℝ}
    {W : Response n α T} {F : Round n α T}

theorem variation_congr (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val)
    (he : ∀ v : Directions n, f v.val = g v.val) :
    variation f u.val = variation g u.val := by
  have hh := state_congr hf hg he
  rw [state_eq,state_eq] at hh
  exact add_left_cancel hh

theorem variation_sub {x : Ambient n} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    variation (fun y => f y - g y) x = variation f x - variation g x := by
  apply eq_sub_iff_add_eq.mpr
  rw [← variation_add (hf.sub hg) hg]
  simp only [sub_add_cancel]

theorem angular_sub (h : Linearized k s A)
    (hf : ContDiffAt ℝ 2 f u.val) (hg : ContDiffAt ℝ 2 g u.val) :
    angular (A u) (fun y => f y - g y) u.val = angular (A u) f u.val - angular (A u) g u.val := by
  rw [h.rate u _ (hf.sub hg),variation_sub hf hg,map_sub,h.rate u _ hf,h.rate u _ hg]


theorem response_unique (h : Linearized k s A) (hA : Symbol α l M A) (hT : 0 < T)
    (hW : Solves A W) (w0 : ∀ u : Directions n, w 0 u.val = 0)
    (spatial : ∀ t : Icc (0:ℝ) T, ∀ u : Directions n, ContDiffAt ℝ 2 (w t) u.val)
    (hw : Continuous (fun p : Directions n × Icc (0:ℝ) T => w p.2 p.1.val))
    (rate : ∀ u : Directions n, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun r => w r u.val)
      (angular (A u) (w t) u.val + F (slabMk u t)) (Icc 0 T) t)
    (x : Directions n) (t : Icc (0:ℝ) T) :
    W F (slabMk x t) = variation (w t) x.val := by
  obtain ⟨v,h0,hv,hv'⟩ := hW.solve F
  have hc : Continuous (fun p : Directions n × Icc (0:ℝ) T => v p.2 p.1.val) := by
    apply (((W F).continuous.comp continuous_slabMk).snd.fst).congr
    rintro ⟨u,r⟩
    change (W F (slabMk u r)).2.1 = v r u.val
    rw [(hv' u r).1]
    rfl
  have he : ∀ r : Icc (0:ℝ) T, ∀ y : Directions n, v r y.val - w r y.val = 0 := by
    apply sphere_unique (w := fun r y => v r y - w r y) h hA hT
    · intro u
      rw [h0,w0,Pi.zero_apply,sub_zero]
    · exact fun r u => (hv r).contDiffAt.sub (spatial r u)
    · exact hc.sub hw
    · intro u r
      rw [angular_sub h (hv r).contDiffAt (spatial r u)]
      exact ((hv' u r).2.sub (rate u r)).congr_deriv (add_sub_add_right_eq_sub _ _ _)
  rw [(hv' x t).1]
  exact variation_congr (hv t).contDiffAt (spatial t x) (fun u => sub_eq_zero.mp (he t u))

end ChristoffelMinkowski.LabelFlow
