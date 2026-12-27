module

public import ChristoffelMinkowski.SmoothSymbolState

/-!
# Uniform setting for the Schauder estimates

The spatial estimates of order two and the multiplier bound put the
jet in a fixed bounded set. The diagonalization of the shape operator
then places it in the compact set of admissible jets. The resulting
equation has bounds independent of the time interval and the centre.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

variable {p : Ambient n} {I : Set ℝ} {C : ℝ} {K : Set (Fin n → ℝ)}

theorem inverse_norm (hp : p ∈ tube n) : ‖p‖⁻¹ ≤ 2 := by
  rw [inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (tube_ne hp))]
  linarith only [hp.1]

theorem gradient_bound (h : Regular W z t) (hp : p ∈ tube n)
    (hj : ‖iteratedFDeriv ℝ 1 (radius W z t) (directionOf p).val‖ ≤ C) :
    ‖_root_.gradient (radius W z t) p‖ ≤ 2 * C := by
  rw [norm_iteratedFDeriv_one] at hj
  rw [_root_.gradient,LinearIsometryEquiv.norm_map,gradient_ray h (tube_ne hp),
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact mul_le_mul (inverse_norm hp) hj (norm_nonneg _) zero_le_two

theorem hessian_bound (h : Regular W z t) (hp : p ∈ tube n)
    (hj : ‖iteratedFDeriv ℝ 2 (radius W z t) (directionOf p).val‖ ≤ C) :
    ‖hessianMatrix (radius W z t) p‖ ≤ 4 * C := by
  have hc := (norm_nonneg _).trans hj
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at hj
  have hb : ‖p‖⁻¹ ^ 2 ≤ 4 := by
    nlinarith only [inverse_norm hp,inv_nonneg.mpr (norm_nonneg p)]
  refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
  rw [hessianMatrix_apply,hessian_ray h (tube_ne hp),norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
  refine mul_le_mul hb ?_ (norm_nonneg _) (by norm_num)
  have he (v w : Ambient n) :=
    ContinuousLinearMap.le_of_opNorm_le _ (ContinuousLinearMap.le_of_opNorm_le _ hj v) w
  simpa only [PiLp.norm_single,norm_one,mul_one] using
    he (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem state_box (g : BellmanChart.Geometry k φ P W z t) (hp : p ∈ tube n)
    (hj : ∀ j ≤ 2, ∀ u : Directions n, ‖iteratedFDeriv ℝ j (radius W z t) u.val‖ ≤ C) :
    state k φ W z t p ∈ box n P C := by
  rw [state_eq]
  have hr : radius W z t p ∈ Icc (2 * P.δ) P.D := by
    rw [radius_ray W z t (tube_ne hp)]
    exact g.radii _
  refine ⟨⟨?_,hp.1.le⟩,abs_le.mp g.multiplier,hr,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    exact hp.2.le
  · rw [mem_closedBall,dist_zero_right]
    exact gradient_bound g.regular hp (hj 1 (by decide) _)
  · rw [mem_closedBall,dist_zero_right (E := MatField (n+1))]
    exact hessian_bound g.regular hp (hj 2 le_rfl _)

theorem state_mem (g : BellmanChart.Geometry k φ P W z t) (hp : p ∈ tube n)
    (hκ : ∀ y, (W t).κ y ∈ K)
    (hj : ∀ j ≤ 2, ∀ u : Directions n, ‖iteratedFDeriv ℝ j (radius W z t) u.val‖ ≤ C) :
    state k φ W z t p ∈ jets P C K := by
  obtain ⟨a,ha⟩ := state_diagonal g (tube_ne hp)
  refine jets_mem (state_box g hp hj) ha (hκ _) (g.pinching _) ?_
  rw [state_theta g (tube_ne hp)]
  exact g.cosine_bound _

theorem exists_setting (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (P : Continuation.Bounds) (C : ℝ) {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hp : ∀ κ ∈ K, ∀ i, 0 < κ i) :
    ∃ G : Jets (n+1) → ℝ, ∃ E l L,
      (∀ β ∈ Ioo (0:ℝ) 1, Setting (tube n) E G β l L) ∧
      ∀ {W : ℝ → Slice n} {z : Ambient n} {I : Set ℝ}
        (h : ∀ t ∈ I, Regular W z t) {t : ℝ}, t ∈ I →
        BellmanChart.Geometry k φ P W z t → (graph h).Evolves k φ →
        (∀ y, (W t).κ y ∈ K) → (∀ j ≤ 2, ∀ u, ‖(graph h).jet j t u‖ ≤ C) →
        ∀ x ∈ tube n, variableJet (mu k φ W) (fun x t => radius W z t x) (x,t) ∈ E ∧
          deriv (fun s => radius W z s x) t =
            G (variableJet (mu k φ W) (fun x t => radius W z t x) (x,t)) := by
  obtain ⟨l,L,hB⟩ := exists_bounds hk hkn P.eps_pos
  refine ⟨op k φ,jets P C K,Annular.lam P l,upperBound P l L,fun β => setting hd hB C hc hp,?_⟩
  intro W z I h t ht g he hκ hj x hx
  exact ⟨state_mem g hx hκ hj,state_equation h ht g he (tube_ne hx)⟩

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
