module

public import ChristoffelMinkowski.Steiner
public import ChristoffelMinkowski.RadialGauss
public import ChristoffelMinkowski.WeakCompactness
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds on the data in Section 7

We measure derivatives on the sphere using the extension constant on
positive rays. On the fixed annulus 1/2 < |x| < 2 the normalization map
has bounded derivatives of every order. A bound on one more derivative
there gives a Lipschitz bound on the sphere, using the chordal distance.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

namespace ChristoffelMinkowski.GuanMa
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {ψ : ℕ → Ambient n → ℝ}

private theorem uniform_zero (ht : WeakLimit.SmoothLimit ψ φ) :
    TendstoUniformlyOn ψ φ atTop (sphere (0 : Ambient n) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht 0) ε hε] with j hj w hw
  have he := hj w hw
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map] at he
  rwa [dist_eq_norm]

theorem uniform_positive (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hs : ∀ j, WeakLimit.StrictData (area n) k (ψ j))
    (ht : WeakLimit.SmoothLimit ψ φ) :
    ∃ δ > 0, ∀ j, ∀ u : Directions n, δ ≤ ψ j u.val := by
  obtain ⟨a,ha,ha'⟩ := isCompact_univ.exists_forall_le' hc.cont.continuousOn (fun u _ => hp u)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (uniform_zero ht) (a / 2) (half_pos ha))
  have hF : Continuous (fun p : Fin N × Directions n => ψ p.1.val p.2.val) :=
    continuous_prod_of_discrete_left.mpr fun i => Newton.Smooth.cont (hs i.val).smooth
  obtain ⟨b,hb,hb'⟩ := isCompact_univ.exists_forall_le' hF.continuousOn
    (fun p _ => (hs p.1.val).positive p.2)
  refine ⟨min b (a / 2), lt_min hb (half_pos ha), fun j u => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · exact (min_le_left _ _).trans (hb' (⟨j,hj⟩,u) trivial)
  have he := hN j hj _ u.prop
  rw [Real.dist_eq, abs_lt] at he
  exact (min_le_right _ _).trans (by linarith [ha' u trivial])

theorem uniform_jets (hc : Newton.Smooth φ)
    (hs : ∀ j, WeakLimit.StrictData (area n) k (ψ j))
    (ht : WeakLimit.SmoothLimit ψ φ) (m : ℕ) :
    JetBound (sphere (0 : Ambient n) 1) ψ m := by
  refine ⟨fun j x hx => (hs j).smooth ⟨x,hx⟩, fun i _ => ?_⟩
  have hcont {g : Ambient n → ℝ} (hg : Newton.Smooth g) :
      Continuous (fun u : Directions n => iteratedFDeriv ℝ i g u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      ((hg u).continuousAt_iteratedFDeriv (by simp)).comp
        (f := Subtype.val) continuous_subtypeVal.continuousAt
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont hc).continuousOn
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.mp (ht i) 1 zero_lt_one)
  have hF : Continuous (fun p : Fin N × Directions n =>
      iteratedFDeriv ℝ i (ψ p.1.val) p.2.val) :=
    continuous_prod_of_discrete_left.mpr fun j => hcont (hs j.val).smooth
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max B (A + 1), fun j x hx => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · exact (hB (⟨j,hj⟩,⟨x,hx⟩) trivial).trans (le_max_left _ _)
  have he := hN j hj x hx
  rw [dist_comm, dist_eq_norm] at he
  exact ((norm_le_norm_sub_add _ _).trans
    ((add_le_add he.le (hA ⟨x,hx⟩ trivial)).trans_eq (add_comm _ _))).trans (le_max_right _ _)

theorem radial_bounds {ι : Type*} {f : ι → Ambient n → ℝ} {m : ℕ}
    (hf : JetBound (sphere (0 : Ambient n) 1) f m) :
    JetBound (tube n) (fun j => f j ∘ unit) m :=
  hf.comp (tube_fixed (fun _ hx => unit_smooth hx) _) (fun _ _ hx => unit_mem (tube_ne hx))

/-- The order ℓ derivatives of the extension constant on rays are
Lipschitz in the Euclidean chordal metric. -/
structure DataBound (ℓ : ℕ) (δ M : ℝ) (φ : Ambient n → ℝ) : Prop where
  smooth : Newton.Smooth φ
  lower : ∀ u : Directions n, δ ≤ φ u.val
  jets : ∀ i ≤ ℓ, ∀ u : Directions n, ‖iteratedFDeriv ℝ i (φ ∘ unit) u.val‖ ≤ M
  lip : ∀ u v : Directions n,
    dist (iteratedFDeriv ℝ ℓ (φ ∘ unit) u.val) (iteratedFDeriv ℝ ℓ (φ ∘ unit) v.val) ≤
      M * dist u.val v.val

private theorem close_ball {u : Directions n} :
    ball u.val (1/2 : ℝ) ⊆ tube n := by
  intro w hw
  have h := abs_norm_sub_norm_le w u.val
  rw [norm_eq_of_mem_sphere, abs_le] at h
  rw [mem_ball, dist_eq_norm] at hw
  change 1 / 2 < ‖w‖ ∧ ‖w‖ < 2
  constructor <;> linarith

theorem data_bounds (hc : Newton.Smooth φ) (hp : ∀ u : Directions n, 0 < φ u.val)
    (hs : ∀ j, WeakLimit.StrictData (area n) k (ψ j))
    (ht : WeakLimit.SmoothLimit ψ φ) (ℓ : ℕ) :
    ∃ δ > 0, ∃ M > 0, ∀ j, DataBound ℓ δ M (ψ j) := by
  obtain ⟨δ,hδ,hl⟩ := uniform_positive hc hp hs ht
  have h := radial_bounds (uniform_jets hc hs ht (ℓ+1))
  obtain ⟨C,hC,hb⟩ := h.uniform
  have hc' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨δ,hδ,4*C,by positivity, fun j => ⟨(hs j).smooth, hl j, ?_, ?_⟩⟩
  · intro i hi u
    exact (hb i (by omega) j _ (tube_sphere n u.prop)).trans (by linarith)
  intro u v
  let f := iteratedFDeriv ℝ ℓ (ψ j ∘ unit)
  rcases lt_or_ge (dist u.val v.val) (1/2 : ℝ) with hdist | hdist
  · have hd (w) (hw : w ∈ ball v.val (1/2 : ℝ)) : DifferentiableAt ℝ f w :=
      (h.smooth j _ (close_ball hw)).differentiableAt_iteratedFDeriv (by simp)
    have hdf (w) (hw : w ∈ ball v.val (1/2 : ℝ)) : ‖fderiv ℝ f w‖ ≤ C := by
      unfold f
      rw [norm_fderiv_iteratedFDeriv]
      exact hb _ le_rfl j _ (close_ball hw)
    change dist (f u.val) (f v.val) ≤ _
    rw [dist_eq_norm, dist_eq_norm]
    exact ((convex_ball v.val (1/2 : ℝ)).norm_image_sub_le_of_norm_fderiv_le hd hdf
      (mem_ball_self (by norm_num)) hdist).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have hu : ‖f u.val‖ ≤ C := hb ℓ (by omega) j _ (tube_sphere n u.prop)
    have hv : ‖f v.val‖ ≤ C := hb ℓ (by omega) j _ (tube_sphere n v.prop)
    exact (dist_le_norm_add_norm _ _).trans ((add_le_add hu hv).trans
      ((show C + C = 4*C*(1/2) by ring).trans_le
        (mul_le_mul_of_nonneg_left hdist (by positivity))))

end ChristoffelMinkowski.GuanMa
