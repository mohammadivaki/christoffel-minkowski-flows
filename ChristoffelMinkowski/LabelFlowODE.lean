module

public import ChristoffelMinkowski.LabelFlowParameters
public import TauCeti.Dynamics.Flow.Variational
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Segment

/-!
# The time-dependent flow of a tangential vector field

On a compact time interval, we first cut the vector field off away from
the unit sphere. Its ambient flow preserves every sphere about the origin.
We repeat the cutoff at each finite order of differentiability. Uniqueness
identifies the resulting flows near each initial direction and final time.
This argument uses smoothness at the initial time without imposing the
equation at earlier times.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}
open TauCeti
open scoped NNReal

variable {v : ℝ → Ambient n → Ambient n} {a : ℝ} {m l : ℕ}

/-- A globally Lipschitz extension agreeing with v near the time interval
times the unit sphere. -/
structure Cutoff (v : ℝ → Ambient n → Ambient n) (a : ℝ) (m : ℕ) where
  V : ℝ → Ambient n → Ambient n
  K : ℝ≥0
  lip : LipschitzWith K (timeDependentSuspension V)
  tangent : ∀ t x, ⟪x,V t x⟫ = 0
  smooth : ContDiff ℝ (m+1 : ℕ) V.uncurry
  agrees : ∀ t ∈ Icc 0 a, ∀ u : Directions n, V.uncurry =ᶠ[𝓝 (t,u.val)] v.uncurry

theorem cutoff_exists (hv : ∀ t x, ⟪x,v t x⟫ = 0)
    (hs : ∀ t ∈ Icc 0 a, ∀ u : Directions n, ContDiffAt ℝ ∞ v.uncurry (t,u.val))
    (m : ℕ) : Nonempty (Cutoff v a m) := by
  let U := {p | ContDiffAt ℝ (m+1 : ℕ) v.uncurry p}
  have ho : IsOpen U := isOpen_setOf_contDiffAt (by simp)
  have hc : IsCompact (Icc 0 a ×ˢ sphere (0 : Ambient n) 1) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hu : Icc 0 a ×ˢ sphere (0 : Ambient n) 1 ⊆ U :=
    fun p hp => contDiffAt_infty.mp (hs p.1 hp.1 ⟨p.2,hp.2⟩) (m+1)
  obtain ⟨χ,hχ,_,h₁,hcχ,ht⟩ := hc.exists_contDiff_cutoff_eventuallyEq_one ho hu
  let V := fun t x => χ (t,x) • v t x
  have hd : ContDiffOn ℝ (m+1 : ℕ) v.uncurry U :=
    fun p (hp : ContDiffAt ℝ (m+1 : ℕ) v.uncurry p) => hp.contDiffWithinAt
  have hV : ContDiff ℝ (m+1 : ℕ) V.uncurry :=
    hd.contDiff_smul_of_tsupport_subset ho (hχ.of_le (by simp)).contDiffOn ht
  have hcomp : HasCompactSupport V.uncurry := hcχ.smul_right (f' := v.uncurry)
  obtain ⟨K,hK⟩ := hV.lipschitzWith_of_hasCompactSupport hcomp (by simp)
  refine ⟨⟨V,K,lipschitzWith_timeDependentSuspension hK,?_,hV,?_⟩⟩
  · intro t x
    simp [V,real_inner_smul_right,hv]
  · intro t ht u
    filter_upwards [h₁ (t,u.val) ⟨ht,u.prop⟩] with p hp
    change χ p • v p.1 p.2 = v p.1 p.2
    rw [hp,one_smul]

namespace Cutoff
variable (A : Cutoff v a m)

def flow := timeDependentFlow A.V A.lip

theorem start (r : ℝ) (x : Ambient n) : A.flow r r x = x :=
  timeDependentFlow_self A.V A.lip r x

theorem deriv_flow (r t : ℝ) (x : Ambient n) :
    HasDerivAt (fun τ => A.flow r τ x) (A.V t (A.flow r t x)) t :=
  hasDerivAt_timeDependentFlow A.V A.lip r t x

theorem norm_flow (r t : ℝ) (x : Ambient n) : ‖A.flow r t x‖ = ‖x‖ := by
  have hd (τ : ℝ) : HasDerivAt (fun u => ‖A.flow r u x‖ ^ 2) 0 τ := by
    simpa only [A.tangent, mul_zero] using (A.deriv_flow r τ x).norm_sq
  have he := is_const_of_deriv_eq_zero (fun τ => (hd τ).differentiableAt)
    (fun τ => (hd τ).deriv) t r
  rw [A.start] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

def sphereFlow (r t : ℝ) (u : Directions n) : Directions n :=
  ⟨A.flow r t u.val, by rw [mem_sphere,dist_zero_right,A.norm_flow,norm_eq_of_mem_sphere]⟩

theorem bijective (r t : ℝ) : Function.Bijective (A.sphereFlow r t) := by
  have hi : Function.LeftInverse (A.sphereFlow t r) (A.sphereFlow r t) :=
    fun u => Subtype.ext (leftInverse_timeDependentFlow A.V A.lip r t u.val)
  have hj : Function.RightInverse (A.sphereFlow t r) (A.sphereFlow r t) :=
    fun u => Subtype.ext (rightInverse_timeDependentFlow A.V A.lip r t u.val)
  exact ⟨hi.injective,hj.surjective⟩

theorem differential (r t : ℝ) (x : Ambient n) :
    Function.Injective (fderiv ℝ (A.flow r t) x) := by
  have hs : ContDiff ℝ 1 A.V.uncurry := A.smooth.of_le (by simp)
  have he := surjective_fderiv_timeDependentFlow A.lip hs r t x
  exact LinearMap.injective_iff_surjective (f := (fderiv ℝ (A.flow r t) x).toLinearMap) |>.mpr he

theorem smooth_flow (r : ℝ) : ContDiff ℝ m (A.flow r).uncurry := by
  have hs : ContDiff ℝ (m : ℕ∞) A.V.uncurry := A.smooth.of_le (by simp)
  have h := (contDiff_timeDependentFlow A.lip hs).comp (f := fun p : ℝ × Ambient n =>
    ((r,p.1),p.2)) ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  simpa only [WithTop.coe_natCast] using! h

theorem solves (ht : t ∈ Icc 0 a) (u : Directions n) :
    HasDerivAt (fun r => A.flow 0 r u.val) (v t (A.flow 0 t u.val)) t := by
  apply (A.deriv_flow 0 t u.val).congr_deriv
  exact (A.agrees t ht (A.sphereFlow 0 t u)).eq_of_nhds

theorem compare (B : Cutoff v a l) (r : ℝ) (x : Ambient n)
    (h : ∀ τ ∈ uIcc 0 r, A.V τ (A.flow 0 τ x) = B.V τ (A.flow 0 τ x)) :
    A.flow 0 r x = B.flow 0 r x := by
  have he : EqOn (fun τ => A.flow 0 τ x) (fun τ => B.flow 0 τ x) (uIcc 0 r) := by
    refine (show IsPreconnected (uIcc 0 r) from isPreconnected_Icc).ode_eqOn (V := B.V.uncurry)
      (fun _ _ => ⟨B.K,univ,univ_mem,fun τ =>
        (lipschitzWith_of_lipschitzWith_timeDependentSuspension B.V B.lip τ).lipschitzOnWith⟩)
      left_mem_uIcc ((A.start 0 x).trans (B.start 0 x).symm) ?_ ?_
    · exact fun τ hτ => ((A.deriv_flow 0 τ x).congr_deriv (h τ hτ)).hasDerivWithinAt
    · exact fun τ _ => (B.deriv_flow 0 τ x).hasDerivWithinAt
  exact he right_mem_uIcc

/-- The two cutoffs agree on all trajectories from nearby initial points,
up to nearby final times. We use the fixed time parameter θ in [0,1]. -/
theorem flow_eventuallyEq (B : Cutoff v a l) (ht : t ∈ Icc 0 a) (u : Directions n) :
    (A.flow 0).uncurry =ᶠ[𝓝 (t,u.val)] (B.flow 0).uncurry := by
  let F := fun p : (ℝ × Ambient n) × ℝ =>
    (p.2 * p.1.1, A.flow 0 (p.2 * p.1.1) p.1.2)
  have hc : Continuous F :=
    (continuous_snd.mul continuous_fst.fst).prodMk ((A.smooth_flow 0).continuous.comp
      ((continuous_snd.mul continuous_fst.fst).prodMk continuous_fst.snd))
  have hnear : ∀ᶠ p in 𝓝 (t,u.val), ∀ θ ∈ Icc (0:ℝ) 1,
      A.V.uncurry (F (p,θ)) = B.V.uncurry (F (p,θ)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    have hτ : θ * t ∈ Icc 0 a := ⟨mul_nonneg hθ.1 ht.1,
      (mul_le_of_le_one_left ht.1 hθ.2).trans ht.2⟩
    have he := (A.agrees _ hτ (A.sphereFlow 0 (θ*t) u)).trans
      (B.agrees _ hτ (A.sphereFlow 0 (θ*t) u)).symm
    exact (hc.tendsto ((t,u.val),θ)).eventually he
  filter_upwards [hnear] with p hp
  apply A.compare B
  intro τ hτ
  rw [← segment_eq_uIcc,segment_eq_image] at hτ
  obtain ⟨θ,hθ,rfl⟩ := hτ
  dsimp only
  rw [smul_zero,zero_add,smul_eq_mul]
  exact hp θ hθ

theorem smooth_at (hs : ∀ t ∈ Icc 0 a, ∀ u : Directions n, ContDiffAt ℝ ∞ v.uncurry (t,u.val))
    (hv : ∀ t x, ⟪x,v t x⟫ = 0) (ht : t ∈ Icc 0 a) (u : Directions n) :
    ContDiffAt ℝ ∞ (A.flow 0).uncurry (t,u.val) := by
  apply contDiffAt_infty.mpr
  intro l
  obtain ⟨B⟩ := cutoff_exists hv hs l
  exact (B.smooth_flow 0).contDiffAt.congr_of_eventuallyEq (A.flow_eventuallyEq B ht u)

theorem labels (hs : ∀ t ∈ Icc 0 a, ∀ u : Directions n, ContDiffAt ℝ ∞ v.uncurry (t,u.val))
    (hv : ∀ t x, ⟪x,v t x⟫ = 0) (ht : t ∈ Icc 0 a) :
    Labels (A.flow 0 t) (A.sphereFlow 0 t) where
  value _ := rfl
  bijective := A.bijective 0 t
  smooth u := (A.smooth_at hs hv ht u).comp (f := fun x => (t,x)) _
    (contDiffAt_const.prodMk contDiffAt_id)
  injective u := (A.differential 0 t u.val).injOn

end Cutoff
end ChristoffelMinkowski.LabelFlow
