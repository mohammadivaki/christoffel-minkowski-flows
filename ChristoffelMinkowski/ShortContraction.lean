module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A contraction for the nonlinear support equation

The operator W solves the linearized equation with vanishing initial data
and returns the spatial derivatives needed to evaluate the speed. The
quantity b contains the time integral of the multiplier and the linear
term in the initial speed. Its Lipschitz constant is small on a short
interval.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff NNReal

namespace ChristoffelMinkowski.Short

namespace Contraction

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E → Y} {z : E} {W : Y →L[ℝ] E} {K L R ε : ℝ}

structure Frozen (F : E → Y) (z : E) (W : Y →L[ℝ] E) (K L : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  solution : ‖W‖ ≤ K
  derivative : ‖fderiv ℝ F z‖ ≤ L
  variation : ∀ u, ‖fderiv ℝ F u - fderiv ℝ F z‖ ≤ L * ‖u - z‖

structure Scales (K L R ε : ℝ) : Prop where
  Kpos : 0 < K
  Lpos : 0 < L
  Rpos : 0 < R
  Rle : R ≤ 1
  small : K * (L * R) ≤ 1 / 8
  perturbation : (1 + K * L) * ε ≤ R / 8

theorem scales_exist (hK : 0 < K) (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R ε : ℝ, R ≤ δ ∧ 0 < ε ∧ Scales K L R ε := by
  let R := min (min δ 1) (1 / 8 / (K * L))
  have hr : 0 < R := by unfold R; positivity
  have he : K * (L * R) ≤ 1 / 8 := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos hK hL)).mp (min_le_right _ _)
  refine ⟨R,R / 8 / (1 + K * L),(min_le_left _ _).trans (min_le_left _ _),by positivity,
    hK,hL,hr,(min_le_left _ _).trans (min_le_right _ _),he,?_⟩
  exact (le_div_iff₀' (by positivity : 0 < 1 + K * L)).mp le_rfl

structure Small (z : E) (R ε : ℝ) (b : E → E) : Prop where
  bound : ∀ u ∈ closedBall z R, ‖b u‖ ≤ ε
  lip : ∀ u ∈ closedBall z R, ∀ v ∈ closedBall z R, ‖b u - b v‖ ≤ ε * ‖u - v‖

def response (W : Y →L[ℝ] E) (D : E →L[ℝ] Y) :=
  ContinuousLinearMap.id ℝ E + W.comp D

def error (F : E → Y) (W : Y →L[ℝ] E) (D : E →L[ℝ] Y) (u : E) :=
  W (F u - D u)

def update (F : E → Y) (z : E) (W : Y →L[ℝ] E) (b : E → E) (u : E) :=
  z + response W (fderiv ℝ F z) (b u) +
    (error F W (fderiv ℝ F z) u - error F W (fderiv ℝ F z) z)

theorem update_eq (F : E → Y) (z : E) (W : Y →L[ℝ] E) (b : E → E) (u : E) :
    update F z W b u =
      z + b u + W (F u - F z - fderiv ℝ F z (u - z - b u)) := by
  simp only [update,response,error,add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,map_sub]
  abel

theorem Frozen.response_bound (h : Frozen F z W K L) :
    ‖response W (fderiv ℝ F z)‖ ≤ 1 + K * L := by
  apply (norm_add_le _ _).trans
  exact add_le_add ContinuousLinearMap.norm_id_le ((W.opNorm_comp_le _).trans
    (mul_le_mul h.solution h.derivative (norm_nonneg _) ((norm_nonneg _).trans h.solution)))

theorem Frozen.error_derivative (h : Frozen F z W K L) (u : E) :
    HasFDerivAt (error F W (fderiv ℝ F z))
      (W.comp (fderiv ℝ F u - fderiv ℝ F z)) u :=
  W.hasFDerivAt.comp u (((h.smooth.differentiable (by simp)) u).hasFDerivAt.sub
    (fderiv ℝ F z).hasFDerivAt)

theorem Frozen.error_small (h : Frozen F z W K L) (hr : Scales K L R ε)
    {u : E} (hu : u ∈ closedBall z R) :
    ‖W.comp (fderiv ℝ F u - fderiv ℝ F z)‖ ≤ 1 / 8 := by
  rw [mem_closedBall,dist_eq_norm] at hu
  exact (W.opNorm_comp_le _).trans ((mul_le_mul h.solution
    ((h.variation u).trans (mul_le_mul_of_nonneg_left hu hr.Lpos.le))
    (norm_nonneg _) hr.Kpos.le).trans hr.small)

theorem Frozen.error_lip (h : Frozen F z W K L) (hr : Scales K L R ε)
    {u v : E} (hu : u ∈ closedBall z R) (hv : v ∈ closedBall z R) :
    ‖error F W (fderiv ℝ F z) u - error F W (fderiv ℝ F z) v‖ ≤ 1 / 8 * ‖u - v‖ :=
  (convex_closedBall z R).norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (h.error_derivative p).differentiableAt)
    (fun p hp => (congrArg norm (h.error_derivative p).fderiv).trans_le (h.error_small hr hp))
    hv hu


variable {b : E → E}

theorem Frozen.bound (h : Frozen F z W K L) (hr : Scales K L R ε) (hb : Small z R ε b)
    {u : E} (hu : u ∈ closedBall z R) : ‖update F z W b u - z‖ ≤ R / 4 := by
  have hc : 0 ≤ 1 + K * L := add_nonneg zero_le_one (mul_pos hr.Kpos hr.Lpos).le
  have hh := ((response _ _).le_of_opNorm_le h.response_bound (b u)).trans
    ((mul_le_mul_of_nonneg_left (hb.bound u hu) hc).trans hr.perturbation)
  have he := (h.error_lip hr hu (mem_closedBall_self hr.Rpos.le)).trans
    (mul_le_mul_of_nonneg_left (show ‖u - z‖ ≤ R from by rwa [← dist_eq_norm]) (by norm_num))
  rw [update,add_assoc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans ((add_le_add hh he).trans_eq (by ring))

theorem Frozen.lip (h : Frozen F z W K L) (hr : Scales K L R ε) (hb : Small z R ε b)
    {u v : E} (hu : u ∈ closedBall z R) (hv : v ∈ closedBall z R) :
    ‖update F z W b u - update F z W b v‖ ≤ 1 / 4 * ‖u - v‖ := by
  have hc : 0 ≤ 1 + K * L := add_nonneg zero_le_one (mul_pos hr.Kpos hr.Lpos).le
  have ht := hr.perturbation.trans (div_le_div_of_nonneg_right hr.Rle (by norm_num))
  have hh := ((response _ _).le_of_opNorm_le h.response_bound (b u - b v)).trans
    (mul_le_mul_of_nonneg_left (hb.lip u hu v hv) hc)
  rw [← mul_assoc] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  rw [update,update,add_sub_add_comm,add_sub_add_left_eq_sub,sub_sub_sub_cancel_right,
    ← map_sub]
  exact (norm_add_le _ _).trans ((add_le_add hh' (h.error_lip hr hu hv)).trans_eq (by ring))

theorem Frozen.exists_solution [CompleteSpace E] (h : Frozen F z W K L)
    (hr : Scales K L R ε) (hb : Small z R ε b) :
    ∃ u : E, ‖u - z‖ ≤ R / 4 ∧
      u = z + b u + W (F u - F z - fderiv ℝ F z (u - z - b u)) := by
  have hm : MapsTo (update F z W b) (closedBall z R) (closedBall z R) := by
    intro u hu
    rw [mem_closedBall,dist_eq_norm]
    exact (h.bound hr hb hu).trans (by linarith [hr.Rpos])
  have hc : ContractingWith (1/4) (hm.restrict _ _ _) := by
    refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr (fun x y => ?_)⟩
    change dist (update F z W b x) (update F z W b y) ≤ ((1/4:ℝ≥0):ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact h.lip hr hb x.property y.property
  obtain ⟨u,hu,he,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
    (mem_closedBall_self hr.Rpos.le) (edist_ne_top _ _)
  have he' : update F z W b u = u := he
  exact ⟨u,(congrArg (fun y => ‖y - z‖) he'.symm).trans_le (h.bound hr hb hu),
    he'.symm.trans (update_eq F z W b u)⟩


/-- For spatial differentiation the multiplier is kept fixed. This leaves a
smooth equation for the unknown spatial derivatives. -/
def residual (F : E → Y) (z : E) (W : Y →L[ℝ] E) (u : E) :=
  u - error F W (fderiv ℝ F z) u

theorem residual_eq (F : E → Y) (z : E) (W : Y →L[ℝ] E) (u v q : E) :
    residual F z W u = residual F z W v + response W (fderiv ℝ F z) q ↔
      u = v + q + W (F u - F v - fderiv ℝ F z (u - v - q)) := by
  rw [residual,residual,sub_eq_iff_eq_add]
  simp only [response,error,add_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,map_sub]
  abel_nf

theorem Frozen.injective (h : Frozen F z W K L) (hr : Scales K L R ε) :
    InjOn (residual F z W) (closedBall z R) := by
  intro u hu v hv he
  have hh := h.error_lip hr hu hv
  rw [residual,residual] at he
  rw [← sub_eq_sub_iff_sub_eq_sub.mp he] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u - v)]))

theorem Frozen.local_inverse [CompleteSpace E] (h : Frozen F z W K L)
    (hr : Scales K L R ε) {u : E} (hu : u ∈ closedBall z R) :
    ∃ V : E → E, ContDiffAt ℝ ∞ V (residual F z W u) ∧ V (residual F z W u) = u ∧
      ∀ᶠ y in 𝓝 (residual F z W u), residual F z W (V y) = y := by
  let Q := W.comp (fderiv ℝ F u - fderiv ℝ F z)
  have hQ : ‖Q‖ < 1 := (h.error_small hr hu).trans_lt (by norm_num)
  let A := ContinuousLinearEquiv.ofUnit (Units.oneSub Q hQ)
  have hd : HasFDerivAt (residual F z W) (A : E →L[ℝ] E) u :=
    (hasFDerivAt_id u).sub (h.error_derivative u)
  have hs : ContDiffAt ℝ ∞ (residual F z W) u :=
    contDiffAt_id.sub (W.contDiff.contDiffAt.comp u
      (h.smooth.contDiffAt.sub (fderiv ℝ F z).contDiff.contDiffAt))
  have hn : (∞:ℕ∞ω) ≠ 0 := by simp
  exact ⟨hs.localInverse hd hn,hs.to_localInverse hd hn,hs.localInverse_apply_image hd hn,
    (hs.hasStrictFDerivAt hd hn).eventually_right_inverse⟩

theorem Frozen.smooth_parameter [CompleteSpace E] (h : Frozen F z W K L)
    (hr : Scales K L R ε) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {u g : P → E} (hu : ‖u p - z‖ < R)
    (hg : ContDiffAt ℝ ∞ g p)
    (he : ∀ᶠ q in 𝓝 p, u q ∈ closedBall z R ∧ residual F z W (u q) = g q) :
    ContDiffAt ℝ ∞ u p := by
  have hp := he.self_of_nhds
  obtain ⟨V,hV,hv,hv'⟩ := h.local_inverse hr hp.1
  rw [hp.2] at hV hv hv'
  have hm : V (g p) ∈ ball z R := by rwa [hv,mem_ball,dist_eq_norm]
  have hc := (hV.continuousAt.comp hg.continuousAt)
  apply (hV.comp p hg).congr_of_eventuallyEq
  filter_upwards [he,hg.continuousAt.eventually hv',
    hc.eventually (isOpen_ball.mem_nhds hm)] with q hq hq' hq''
  exact h.injective hr hq.1 (ball_subset_closedBall hq'') (hq.2.trans hq'.symm)

end Contraction
end ChristoffelMinkowski.Short

