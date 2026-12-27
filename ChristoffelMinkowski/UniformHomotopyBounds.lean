module

public import ChristoffelMinkowski.EllipticBounds

/-!
# Uniform estimates on compact sets of admissible homotopy parameters

The limit of a sequence of strict data need only be positive and smooth.
This allows the parameter set to include the endpoint of the homotopy,
where the support Hessian of the root can be singular. The index set can
include several solutions for a single parameter.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Continuation

variable {n k : ℕ} {ι : Type*} {φ : Ambient n → ℝ} {a : ι → Param n} {P : Set (Param n)}

/-- On a compact set of admissible parameters, the strict members of the
family have a common positive lower bound and common C^{ℓ,1} bounds. -/
theorem compact_data_bounds (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hP : IsCompact P) (hpa : P ⊆ admissible k φ) (ha : ∀ i, a i ∈ P)
    (hs : ∀ i, WeakLimit.StrictData (area n) k (data k φ (a i))) (ℓ : ℕ) :
    ∃ δ > 0, ∃ M > 0, ∀ i, GuanMa.DataBound ℓ δ M (data k φ (a i)) := by
  by_contra! h
  let D (j : ℕ) : ℝ := (j : ℝ) + 1
  have hD (j : ℕ) : 0 < D j := by unfold D; positivity
  choose b hb using fun j : ℕ => h (D j)⁻¹ (inv_pos.mpr (hD j)) (D j) (hD j)
  obtain ⟨p,hpP,σ,hσ,hlim⟩ := hP.tendsto_subseq (x := fun j => a (b j)) (fun j => ha (b j))
  have hg : ∀ u : Directions n, 0 < gap k φ p u.val := hpa hpP
  have hF (x) (hx : x ∈ sphere (0 : Ambient n) 1) :
      ContDiffAt ℝ ∞ (Homotopy.extension k φ).uncurry (p.ofLp, x) :=
    Homotopy.smooth_extension (hc ⟨x,hx⟩) (hp ⟨x,hx⟩) (hg ⟨x,hx⟩)
  have hc' : Newton.Smooth (data k φ p) := fun u =>
    (hF u.val u.prop).comp (f := fun x => (p.ofLp,x)) u.val
      (contDiffAt_const.prodMk contDiffAt_id)
  have hp' (u : Directions n) : 0 < data k φ p u.val := inv_pos.mpr (pow_pos (hg u) k)
  have ht : WeakLimit.SmoothLimit (fun j => data k φ (a (b (σ j)))) (data k φ p) := by
    have hl := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Ambient n)).continuous.tendsto p).comp hlim
    intro m
    have hu := Homotopy.uniform_partial_derivative hF m
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    exact hl.eventually (hu ε hε)
  obtain ⟨δ,hδ,M,_,hψ⟩ := GuanMa.data_bounds hc' hp' (fun j => hs (b (σ j))) ht ℓ
  obtain ⟨j,hj⟩ := exists_nat_gt (max δ⁻¹ M)
  have hle : max δ⁻¹ M ≤ D (σ j) := by
    have h' : (j : ℝ) ≤ σ j := Nat.cast_le.mpr (hσ.id_le j)
    exact hj.le.trans (h'.trans (le_add_of_nonneg_right zero_le_one))
  have hl := (inv_le_comm₀ (hD (σ j)) hδ).mpr ((le_max_left _ _).trans hle)
  have hu := (le_max_right _ _).trans hle
  exact hb (σ j) ⟨(hψ j).smooth,fun u => hl.trans ((hψ j).lower u),
    fun i hi u => ((hψ j).jets i hi u).trans hu,
    fun u v => ((hψ j).lip u v).trans (mul_le_mul_of_nonneg_right hu dist_nonneg)⟩

/-- The uniform estimate from the trace bound and the interior estimates
for the Hessian equation on the product. -/
theorem uniform_of_data_bounds (hk : 0 < k) (hkn : k ≤ n)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hP : IsCompact P) (hpa : P ⊆ admissible k φ) (ha : ∀ j, a j ∈ P)
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hψ : ∀ j, GuanMa.DataBound 1 δ M (data k φ (a j)))
    (B : ι → WeakLimit.Support (Ambient n) n)
    (hB : ∀ j, (B j).Strict ∧ (B j).Solves k (data k φ (a j))) (m : ℕ) :
    JetBound (sphere (0 : Ambient n) 1) (fun j => Cone.support (B j)) m := by
  obtain ⟨R,l,L,_,_,h₂⟩ := GuanMa.second_order (n := n) hk hkn le_rfl hδ hM
  have hb (j) := h₂ _ (hψ j) _ (hB j).1 (hB j).2
  have hg (j x) (hx : x ∈ annulus n) : gradient (f (B j) (a j)) x ∈ gradients R P :=
    gradient_mem (hB j).1 (ha j) (hb j) hx
  obtain ⟨C,hC⟩ := (gradients_compact R hP).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  have hz (j x) (hx : x ∈ annulus n) : |f (B j) (a j) x| ≤ C * 2 := by
    rw [euler (hB j).1 hx]
    have hn : ‖gradient (f (B j) (a j)) x‖ ≤ C := hC _ (hg j x hx)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hn hx.2.le (norm_nonneg _) ((norm_nonneg _).trans hn))
  have h := Hessian.stationary (f := fun j => f (B j) (a j)) hk (hkn.trans (le_dim n))
    (annulus_open n) (section_compact n) (section_sub n)
    (domain_open hc hp) (fun _ h => rhs_smooth hc hp h)
    ((points_compact n).prod (gradients_compact R hP)) (in_domain hpa R)
    (matrices_compact (dim n) n k δ R) (matrices_strict hδ hkn)
    (fun j _ hx => smooth (B j) (a j) (tube_ne hx.1)) hz
    (fun j x hx => ⟨annulus_sub n hx,hg j x hx⟩)
    (fun j _ hx => matrix_mem (hB j).1 (hB j).2 (hb j) (hψ j).lower hx)
    (fun j _ hx => stationary_equation hk hkn (hB j).1 (hB j).2 hx) m
  have hf : JetBound (sphere (0 : Ambient n) 1) (fun _ : ι => ⇑(lift n)) m :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl (fun _ _ => (lift n).contDiff.contDiffAt)
  simpa only [Function.comp_def,restrict] using h.comp hf (fun _ w hw => ⟨w,hw,rfl⟩)

/-- The bound on a fixed neighborhood of the sphere for all the
solutions indexed by ι after translation to the Steiner point. -/
theorem uniform_compact (hk : 0 < k) (hkn : k ≤ n)
    (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hP : IsCompact P) (hpa : P ⊆ admissible k φ) (ha : ∀ j, a j ∈ P)
    (hs : ∀ j, WeakLimit.StrictData (area n) k (data k φ (a j)))
    (B : ι → WeakLimit.Support (Ambient n) n)
    (hB : ∀ j, (B j).Strict ∧ (B j).Solves k (data k φ (a j))) (m : ℕ) :
    JetBound (tube n) (fun j => (GuanMa.radial (GuanMa.normalize (B j) (hB j).1)).s) m := by
  obtain ⟨δ,hδ,M,hM,hψ⟩ := compact_data_bounds hc hp hP hpa ha hs 1
  let A := fun j => GuanMa.normalize (B j) (hB j).1
  have hA (j) : (A j).Strict ∧ (A j).Solves k (data k φ (a j)) := hB j
  have h := uniform_of_data_bounds hk hkn hc hp hP hpa ha hδ hM hψ A hA m
  apply (GuanMa.radial_bounds h).congr (tube_open n)
  intro j w hw
  exact (Cone.restrict (A j) ⟨_,unit_mem (tube_ne hw)⟩).symm

end ChristoffelMinkowski.Spherical.ProductSupport
