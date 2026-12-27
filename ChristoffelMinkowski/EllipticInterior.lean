module

public import ChristoffelMinkowski.NewtonParabolic
import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.InteriorRegularity
import Mathlib.Tactic.FunProp

/-!
# Interior estimates for a family of stationary solutions

We apply the Evans–Krylov and Schauder regularity theorem of PaperLib
on the time interval (0,1] to functions independent of time. The bounds
depend on the common compact sets of gradients and Hessians.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Function
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.Hessian
open ProductSupport TauCeti.PDE
open Continuation (JetBound)

abbrev Jet (d : ℕ) := Vec d × ℝ × ℝ × Vec d × Mat d

def equation {d : ℕ} (k : ℕ) (g : Vec d × Vec d → ℝ)
    (x : Vec d) (_t _s : ℝ) (p : Vec d) (R : Mat d) := root k R - g (x,p)

def openJets {d : ℕ} (k : ℕ) (V : Set (Vec d × Vec d)) :=
  {q : Jet d | (q.1,q.2.2.2.1) ∈ V ∧ q.2.2.2.2 ∈ cone d k}

def jets {d : ℕ} (D : Set (Vec d × Vec d)) (B : ℝ) (H : Set (Mat d)) :=
  (fun w : (Vec d × Vec d) × ℝ × ℝ × Mat d => (w.1.1,w.2.1,w.2.2.1,w.1.2,w.2.2.2)) ''
    (D ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (-B) B ×ˢ H)

variable {d k : ℕ} {V D : Set (Vec d × Vec d)} {H : Set (Mat d)} {B : ℝ}
  {g : Vec d × Vec d → ℝ}

theorem jets_open (k : ℕ) (hv : IsOpen V) : IsOpen (openJets k V) :=
  (hv.preimage (show Continuous (fun q : Jet d => (q.1,q.2.2.2.1)) by fun_prop)).inter
    ((cone_open d k).preimage (show Continuous (fun q : Jet d => q.2.2.2.2) by fun_prop))

theorem jets_compact (hD : IsCompact D) (hH : IsCompact H) (B : ℝ) :
    IsCompact (jets D B H) :=
  (hD.prod (isCompact_Icc.prod (isCompact_Icc.prod hH))).image (by fun_prop)

theorem jets_sub (hD : D ⊆ V) (hH : ∀ R ∈ H, IsStrictKAdmKW k R) (B : ℝ) :
    jets D B H ⊆ openJets k V := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨hD hw.1, ((isStrictKAdmKW_iff _ _).mp (hH _ hw.2.2.2)).2⟩

theorem jets_bound (hD : IsCompact D) (hH : IsCompact H) (B : ℝ) :
    ∃ M ≥ 0, ∀ q ∈ jets D B H, |q.2.2.1| + ‖q.2.2.2.1‖ +
      (∑ i, ∑ j, |q.2.2.2.2 i j|) ≤ M := by
  let w := fun q : Jet d => |q.2.2.1| + ‖q.2.2.2.1‖ + (∑ i, ∑ j, |q.2.2.2.2 i j|)
  have hw : Continuous w := by unfold w; fun_prop
  obtain ⟨C,hC⟩ := (jets_compact hD hH B).exists_bound_of_continuousOn hw.continuousOn
  exact ⟨|C|,abs_nonneg _,fun q hq => (le_abs_self (w q)).trans
    ((Real.norm_eq_abs _).ge.trans ((hC q hq).trans (le_abs_self _)))⟩

theorem eq_smooth (hk : 0 < k) (hg : ∀ p ∈ V, ContDiffAt ℝ ∞ g p) :
    ContDiffOn ℝ ∞ (fun q : Jet d => equation k g q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (openJets k V) := by
  intro q hq
  exact (((smooth hk hq.2).comp (f := fun z : Jet d => z.2.2.2.2) q (by fun_prop)).sub
    ((hg _ hq.1).comp (f := fun z : Jet d => (z.1,z.2.2.2.1)) q (by fun_prop))).contDiffWithinAt

theorem eq_concave (hk : 0 < k) (hkd : k ≤ d) (x : Vec d) (t z : ℝ)
    (p : Vec d) (R S : Mat d) (hr : R.IsSymm) (hs : S.IsSymm)
    (hc : ∀ θ ∈ Icc (0 : ℝ) 1, (x,t,z,p,(1-θ) • R + θ • S) ∈ openJets k V)
    (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (1-θ) * equation k g x t z p R + θ * equation k g x t z p S ≤
      equation k g x t z p ((1-θ) • R + θ • S) := by
  have hR : R ∈ cone d k := by simpa using (hc 0 (left_mem_Icc.mpr zero_le_one)).2
  have hS : S ∈ cone d k := by simpa using (hc 1 (right_mem_Icc.mpr zero_le_one)).2
  unfold equation
  linarith only [concave hk hkd hr hs hR hS hθ]

variable {ι : Type*} {U K : Set (Vec d)} {f : ι → Vec d → ℝ}

/-- The stationary case of the interior estimates for the kth root of
the Hessian operator, with a smooth right hand side depending on (x,Du). -/
theorem stationary (hk : 0 < k) (hkd : k ≤ d)
    (hu : IsOpen U) (hK : IsCompact K) (hku : K ⊆ U)
    (hv : IsOpen V) (hg : ∀ p ∈ V, ContDiffAt ℝ ∞ g p)
    (hD : IsCompact D) (hd : D ⊆ V) (hH : IsCompact H) (hh : ∀ R ∈ H, IsStrictKAdmKW k R)
    (hs : ∀ i, ∀ x ∈ U, ContDiffAt ℝ ∞ (f i) x)
    (hb : ∀ i, ∀ x ∈ U, |f i x| ≤ B)
    (hp : ∀ i, ∀ x ∈ U, (x,gradient (f i) x) ∈ D)
    (hr : ∀ i, ∀ x ∈ U, hessianMatrix (f i) x ∈ H)
    (he : ∀ i, ∀ x ∈ U, root k (hessianMatrix (f i) x) = g (x,gradient (f i) x))
    (m : ℕ) : JetBound K f m := by
  obtain ⟨a,b,ha,hab,hell⟩ := ellipticity hk hkd hH hh
  obtain ⟨M,hM,hjet⟩ := jets_bound hD hH B
  have h := (evansKrylov_positiveTime_regularity (F := equation k g) (hk.trans_le hkd)
    hu hK hku (jets_open k hv) (fun _ _ _ _ _ _ r s h₁ h₂ _ ht =>
      ⟨h₁.1,cone_segment hkd r s h₁.2 h₂.2 ht⟩)
    (jets_compact hD hH B) (jets_sub hd hh B) (eq_smooth hk hg)
    (eq_concave hk hkd) ha hab hM zero_lt_one).2
  let w := fun i (x : Vec d) (_ : ℝ) => f i x
  have hw (i) (z : Vec d × ℝ) (hz : z.1 ∈ U) :
      ContDiffAt ℝ ∞ (uncurry (w i)) z :=
    (hs i _ hz).comp (f := Prod.fst) z contDiffAt_fst
  have hj (i) (x) (hx : x ∈ U) (t) (ht : t ∈ Ioc (0:ℝ) 1) :
      (x,t,f i x,gradient (f i) x,hessianMatrix (f i) x) ∈ jets D B H :=
    ⟨((x,gradient (f i) x),t,f i x,hessianMatrix (f i) x),
      ⟨hp i x hx, Ioc_subset_Icc_self ht, abs_le.mp (hb i x hx), hr i x hx⟩, rfl⟩
  have hh' : JetBound (K ×ˢ ({1} : Set ℝ)) (fun i => uncurry (w i)) m := by
    refine ⟨fun i z hz => hw i z (hku hz.1), fun l _ => ?_⟩
    obtain ⟨C,_,hC⟩ := h l
    refine ⟨C, fun i z hz => hC 0 1 (w i) (by norm_num) (fun y hy => hw i y hy.1)
      (hj i) ?_ ?_ ?_ z ?_⟩
    · intro x hx t _
      change deriv (fun _ : ℝ => f i x) t = root k (hessianMatrix (f i) x) - g _
      rw [deriv_const,he i x hx,sub_self]
    · exact fun x hx _ _ => hell _ (hr i x hx) _
    · intro x hx t ht
      change |f i x| + ‖gradient (f i) x‖ + |deriv (fun _ : ℝ => f i x) t| +
        (∑ a, ∑ b, |hessianMatrix (f i) x a b|) ≤ M
      rw [deriv_const,abs_zero,add_zero]
      exact hjet _ (hj i x hx t ht)
    · exact ⟨hz.1,by rw [show z.2 = 1 from hz.2]; simp⟩
  exact hh'.comp (Continuation.JetBound.fixed (w := fun x => (x,(1:ℝ))) hK (Subset.rfl) (by
    intros; fun_prop)) (fun _ _ hx => ⟨hx,rfl⟩)

end ChristoffelMinkowski.Spherical.Hessian
