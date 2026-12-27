module

public import ChristoffelMinkowski.Gauss
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Smooth subsequences in Sections 6 and 7

We work with ambient extensions of the functions on the sphere. The compact
set K can be a closed annulus in an open annulus U. Bounds for the next
derivative imply equicontinuity on K. Arzelà–Ascoli and compactness of the
countable product yield a single subsequence for all orders. We identify
the derivatives of the limit in the interior of K.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology BoundedContinuousFunction
open scoped ContDiff

namespace ChristoffelMinkowski.Compactness

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U K : Set E} {f : ℕ → E → F} {B : ℕ → ℝ}

private theorem finite_jet [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (m : ℕ) :
    FiniteDimensional ℝ (E [×m]→L[ℝ] F) := by
  induction m with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E F).symm.toLinearEquiv.finiteDimensional
  | succ m ih =>
    let := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (n := m) (fun _ => E) F).symm.toLinearEquiv.finiteDimensional

private theorem equicontinuous_jet (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ m i, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ B m) (m : ℕ) :
    Equicontinuous (fun (i : ℕ) (x : K) => iteratedFDeriv ℝ m (f i) x.val) := by
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x.val (hKU x.prop)
  let C := max 1 (B (m+1))
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hc), fun y hy i => ?_⟩
  have hd : dist y.val x.val < min r (ε / C) := hy
  have hdiff (z : E) (hz : z ∈ ball x.val r) :
      DifferentiableAt ℝ (iteratedFDeriv ℝ m (f i)) z :=
    ((hf i).contDiffAt (hU.mem_nhds (hball hz))).differentiableAt_iteratedFDeriv (by simp)
  have hbound (z : E) (hz : z ∈ ball x.val r) :
      ‖fderiv ℝ (iteratedFDeriv ℝ m (f i)) z‖ ≤ C := by
    rw [norm_fderiv_iteratedFDeriv]
    exact (hb _ i z (hball hz)).trans (le_max_right _ _)
  rw [dist_comm, dist_eq_norm]
  refine ((convex_ball x.val r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (mem_ball_self hr) (show y.val ∈ ball x.val r from (lt_min_iff.mp hd).1)).trans_lt ?_
  rw [← dist_eq_norm]
  exact (lt_div_iff₀' hc).mp (lt_min_iff.mp hd).2

/-- All orders converge uniformly on K along the same subsequence. -/
theorem jets_subseq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ m i, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ B m) :
    ∃ (σ : ℕ → ℕ) (J : ∀ m : ℕ, E → E [×m]→L[ℝ] F), StrictMono σ ∧
      ∀ m, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f (σ i))) (J m) atTop K := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont (m i : ℕ) : ContinuousOn (iteratedFDeriv ℝ m (f i)) K :=
    fun _ hx => (((hf i).contDiffAt (hU.mem_nhds (hKU hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  let A (m i : ℕ) : K →ᵇ (E [×m]→L[ℝ] F) :=
    mkOfCompact ⟨_, (hcont m i).domRestrict⟩
  have hc (m : ℕ) : IsCompact (closure (range (A m))) := by
    let := finite_jet (E := E) (F := F) m
    apply arzela_ascoli _ (isCompact_closedBall (0 : E [×m]→L[ℝ] F) (B m))
    · rintro _ x ⟨i, rfl⟩
      exact mem_closedBall_zero_iff.mpr (hb m i _ (hKU x.prop))
    · intro x
      apply Metric.equicontinuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, he⟩ := Metric.equicontinuousAt_iff.mp
        (equicontinuous_jet hU hKU hf hb m x) ε hε
      refine ⟨δ, hδ, ?_⟩
      rintro y hy ⟨_, i, rfl⟩
      exact he y hy i
  obtain ⟨g, _, σ, hσ, hg⟩ := (isCompact_pi_infinite hc).tendsto_subseq
    (x := fun i m => A m i) (fun i m => subset_closure (mem_range_self i))
  refine ⟨σ, fun m x => if hx : x ∈ K then g m ⟨x, hx⟩ else 0, hσ, fun m => ?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun i => A m (σ i)) atTop (𝓝 (g m)) := tendsto_pi_nhds.mp hg m
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with i hi x hx
  rw [dite_eq_left hx]
  exact (dist_coe_le_dist (f := g m) (g := A m (σ i)) ⟨x, hx⟩).trans_lt
    ((dist_comm _ _).trans_lt hi)

/-- Uniform convergence of consecutive derivatives identifies their limits
on an open set. -/
theorem identify_jets {J : ∀ m : ℕ, E → E [×m]→L[ℝ] F} (hU : IsOpen U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hJ : ∀ m, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f i)) (J m) atTop U) :
    ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧ ∀ m, EqOn (J m) (iteratedFDeriv ℝ m g) U := by
  let L (m : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (n := m) (fun _ => E) F
  have hd (m : ℕ) (x : E) (hx : x ∈ U) :
      HasFDerivAt (J m) (L m (J (m+1) x)) x := by
    refine hasFDerivAt_of_tendstoUniformlyOn (g' := fun x => L m (J (m+1) x))
      (f' := fun i => fderiv ℝ (iteratedFDeriv ℝ m (f i))) hU ?_ ?_
      (fun y hy => (hJ m).tendsto_at hy) hx
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hJ (m+1)) ε hε] with i hi y hy
      rw [fderiv_iteratedFDeriv, Function.comp_apply]
      exact ((L m).isometry.dist_eq _ _).trans_lt (hi y hy)
    · intro i y hy
      exact (((hf i).contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by simp)).hasFDerivAt
  let g := fun x => continuousMultilinearCurryFin0 ℝ E F (J 0 x)
  have he (m : ℕ) : EqOn (J m) (iteratedFDeriv ℝ m g) U := by
    induction m with
    | zero =>
      intro x _
      rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ E F).symm_apply_apply _).symm
    | succ m ih =>
      intro x hx
      have hh : J m =ᶠ[𝓝 x] iteratedFDeriv ℝ m g :=
        eventually_of_mem (hU.mem_nhds hx) fun _ hy => ih hy
      apply (L m).injective
      rw [← (hd m x hx).fderiv, hh.fderiv_eq, fderiv_iteratedFDeriv]
      rfl
  refine ⟨g, contDiffOn_of_differentiableOn ?_, he⟩
  intro m _
  have hdiff : DifferentiableOn ℝ (J m) U :=
    fun x hx => (hd m x hx).differentiableAt.differentiableWithinAt
  exact hdiff.congr fun x hx =>
    (iteratedFDerivWithin_of_isOpen m hU hx).trans (he m hx).symm

/-- Smooth compactness on the interior of a compact set. -/
theorem smooth_subseq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ m i, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ B m) :
    ∃ (σ : ℕ → ℕ) (g : E → F), StrictMono σ ∧ ContDiffOn ℝ ∞ g (interior K) ∧
      ∀ m, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f (σ i)))
        (iteratedFDeriv ℝ m g) atTop (interior K) := by
  obtain ⟨σ, J, hσ, hJ⟩ := jets_subseq hU hK hKU hf hb
  obtain ⟨g, hg, he⟩ := identify_jets (f := f ∘ σ) (J := J) isOpen_interior
    (fun i => (hf (σ i)).mono (interior_subset.trans hKU))
    (fun m => (hJ m).mono interior_subset)
  exact ⟨σ, g, hσ, hg, fun m => ((hJ m).mono interior_subset).congr_right (he m)⟩

/-- Bounds on a fixed open neighborhood of the unit sphere suffice. -/
theorem sphere_subseq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hU : IsOpen U) (hSU : sphere (0 : E) 1 ⊆ U)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hb : ∀ m i, ∀ x ∈ U, ‖iteratedFDeriv ℝ m (f i) x‖ ≤ B m) :
    ∃ (σ : ℕ → ℕ) (g : E → F), StrictMono σ ∧
      (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ ∞ g x) ∧
      ∀ m, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ m (f (σ i)))
        (iteratedFDeriv ℝ m g) atTop (sphere (0 : E) 1) := by
  obtain ⟨K, hK, hs, hKU⟩ := exists_compact_between (isCompact_sphere _ _) hU hSU
  obtain ⟨σ, g, hσ, hg, ht⟩ := smooth_subseq hU hK hKU hf hb
  exact ⟨σ, g, hσ, fun _ hx => hg.contDiffAt (isOpen_interior.mem_nhds (hs hx)),
    fun m => (ht m).mono hs⟩

end ChristoffelMinkowski.Compactness
