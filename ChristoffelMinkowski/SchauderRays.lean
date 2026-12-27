module

public import ChristoffelMinkowski.AndrewsTimeSpatial
public import ChristoffelMinkowski.RadialLowerOrder
public import ChristoffelMinkowski.SchauderBase
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# The two-jet of the degree zero extension

The factors in the gradient and Hessian are the inverse ray length
and its square. On the fixed annulus the map from the derivatives at
the direction to these two derivatives is uniformly Lipschitz.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Function InnerProductSpace TauCeti.PDE
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.Expansion

open Spherical SpatialSchauder

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n}
    {I : Set ℝ} {G : Graph W z I} {x y : Ambient n} {t r α B C L M : ℝ}

abbrev Parts (n : ℕ) := ℝ × Ambient n × MatField (n+1)

def extend (p : ℝ × SecondJet n) : Parts n :=
  (p.2.1.2.1, (toDual ℝ (Ambient n)).symm (p.1⁻¹ • p.2.1.2.2),
    fun i j => p.1⁻¹ ^ 2 * p.2.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))

theorem smooth {p : ℝ × SecondJet n} (hp : p.1 ≠ 0) : ContDiffAt ℝ ∞ extend p := by
  have hh : ContDiffAt ℝ ∞ (fun q : ℝ × SecondJet n => q.1⁻¹) p := contDiffAt_fst.inv hp
  refine contDiffAt_snd.fst.snd.fst.prodMk <| ContDiffAt.prodMk
    ((toDual ℝ (Ambient n)).symm.contDiff.contDiffAt.comp _
      (hh.smul contDiffAt_snd.fst.snd.snd)) ?_
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact (hh.pow 2).mul ((contDiffAt_snd.snd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)

theorem at_ray {f : Ambient n → ℝ} (hf : OnRays f) (hx : x ≠ 0) :
    extend (‖x‖, dataAt f (directionOf x)) = (f x,gradient f x,hessianMatrix f x) := by
  let v := directionOf x
  have hp := norm_pos_iff.mpr hx
  have hv : v.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have he : ‖x‖ • v.val = x := norm_smul_directionOf x
  have h₀ := hf.scale v.val _ hp
  have h₁ := hf.first hv hp
  rw [he] at h₀ h₁
  refine Prod.ext h₀.symm (Prod.ext (congrArg (toDual ℝ (Ambient n)).symm h₁.symm) ?_)
  ext i j
  have h := hf.second hv hp (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  rw [he] at h
  exact h.symm.trans (hessianMatrix_apply f x i j).symm

def domain (n : ℕ) (C : ℝ) : Set (ℝ × SecondJet n) :=
  Icc (1/2) 2 ×ˢ closedBall 0 (max 1 C)

theorem mem_domain (hc : UniformJets G I 2 C) (ht : t ∈ I) (hx : x ∈ tube n) :
    (‖x‖, dataAt (G.ρ t) (directionOf x)) ∈ domain n C := by
  let v := directionOf x
  have h₀ := hc 0 (by decide) t ht v
  have h₁ := hc 1 (by decide) t ht v
  have h₂ := hc 2 le_rfl t ht v
  rw [Graph.jet,norm_iteratedFDeriv_zero] at h₀
  rw [Graph.jet,norm_iteratedFDeriv_one] at h₁
  rw [Graph.jet,← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h₂
  refine ⟨⟨hx.1.le,hx.2.le⟩,?_⟩
  change dataAt (G.ρ t) v ∈ closedBall (0 : SecondJet n) (max 1 C)
  rw [mem_closedBall,dist_zero_right (E := SecondJet n)]
  simp only [dataAt,Prod.norm_def,max_le_iff,norm_eq_of_mem_sphere]
  have hC : C ≤ max 1 C := le_max_right _ _
  exact ⟨⟨le_max_left _ _,h₀.trans hC,h₁.trans hC⟩,h₂.trans hC⟩

theorem lipschitz (n : ℕ) (C : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ domain n C, ∀ q ∈ domain n C,
      dist (extend p) (extend q) ≤ K * dist p q := by
  have : ProperSpace (SecondJet n) := FiniteDimensional.proper ℝ (SecondJet n)
  have hc : IsCompact (domain n C) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hl : LocallyLipschitzOn (domain n C) extend := by
    intro x hx
    have hh := smooth (p := x) (ne_of_gt (lt_of_lt_of_le (by norm_num) hx.1.1))
    obtain ⟨K,s,hm,hk⟩ := (hh.of_le (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := extend (n := n)) (s := domain n C) hc hl
  exact ⟨K,K.coe_nonneg,LipschitzOnWith.dist_le_mul (f := extend (n := n)) (K := K) hK⟩

theorem directions (hx : x ∈ tube n) (y : Ambient n) :
    dist (directionOf x) (directionOf y) ≤ 4 * dist x y := by
  let u := directionOf x
  let v := directionOf y
  have he : ‖x‖ • (u.val-v.val) = (x-y) + (‖y‖ - ‖x‖) • v.val := by
    rw [smul_sub,sub_smul,show ‖x‖ • u.val = x from norm_smul_directionOf _,
      show ‖y‖ • v.val = y from norm_smul_directionOf _]
    abel
  have hi := norm_add_le (x-y) ((‖y‖ - ‖x‖) • v.val)
  rw [← he,norm_smul_of_nonneg (norm_nonneg x),norm_smul,norm_eq_of_mem_sphere,mul_one,
    Real.norm_eq_abs,abs_sub_comm] at hi
  change dist u.val v.val ≤ _
  rw [dist_eq_norm,dist_eq_norm]
  linarith [abs_norm_sub_norm_le x y,mul_le_mul_of_nonneg_right hx.1.le (norm_nonneg (u.val-v.val))]

theorem variableJet_eq (hg : G.RadiallyConstant) (ht : t ∈ I) (hx : x ∈ tube n)
    (μ : ℝ → ℝ) : variableJet μ (fun y r => G.ρ r y) (x,t) =
      (x, μ t, extend (‖x‖,dataAt (G.ρ t) (directionOf x))) := by
  rw [at_ray (onRays hg ht) (tube_ne hx)]
  rfl

end ChristoffelMinkowski.Continuation.Radial.Expansion
