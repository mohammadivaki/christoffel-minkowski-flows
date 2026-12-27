module

public import ChristoffelMinkowski.RadialEvolution
public import ChristoffelMinkowski.RadialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Second derivatives in radial coordinates

An interior ball centered at z bounds the angle between a ray and the
normal. An interior tangent ball bounds the normal component of the
acceleration of a curve on the boundary. We apply the two estimates to the
radial graph. The function b(w) = ρ(w)/‖w‖ is convenient since a point
on this graph has the form z + b(w) w.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical RadialSlice

variable {n : ℕ} {u : Directions n} {v z : Ambient n} {b : Ambient n → ℝ}
    {ρ D c : ℝ}

theorem acceleration {X V : ℝ → Ambient n} {N a : Ambient n}
    (hρ : 0 < ρ)
    (hc : ∀ s, 0 ≤ ⟪X 0 - X s,N⟫ ∧ 2 * ρ * ⟪X 0 - X s,N⟫ ≤ ‖X 0 - X s‖ ^ 2)
    (hv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt X (V s) s) (ha : HasDerivAt V a 0) :
    ⟪V 0,N⟫ = 0 ∧ |⟪a,N⟫| ≤ ‖V 0‖ ^ 2 / ρ := by
  let f := fun s => X 0 - X s
  have hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (-V s) s :=
    hv.mono fun s hs => hs.const_sub _
  have h₀ : f 0 = 0 := sub_self _
  have hm (s : ℝ) : ⟪f 0,N⟫ ≤ ⟪f s,N⟫ := by
    rw [h₀, inner_zero_left]
    exact (hc s).1
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => ⟪f r,N⟫) ⟪-V s,N⟫ s := by
    filter_upwards [hf] with s hs
    simpa using hs.inner ℝ (hasDerivAt_const _ N)
  have he : HasDerivAt (fun s => ⟪-V s,N⟫) ⟪-a,N⟫ 0 := by
    simpa using ha.neg.inner ℝ (hasDerivAt_const _ N)
  have ht := (show IsLocalMin (fun r => ⟪f r,N⟫) 0 from
    Eventually.of_forall hm).hasDerivAt_eq_zero hd.self_of_nhds
  have hn := WeakLimit.second_nonneg hm hd he
  have hm' (s : ℝ) : ‖f 0‖^2 - 2*ρ*⟪f 0,N⟫ ≤ ‖f s‖^2 - 2*ρ*⟪f s,N⟫ := by
    rw [h₀, norm_zero, inner_zero_left, mul_zero, sub_zero, sq, zero_mul]
    exact sub_nonneg.mpr (hc s).2
  have hq := WeakLimit.second_nonneg hm'
    ((hf.and hd).mono fun _ h => h.1.norm_sq.sub (h.2.const_mul (2*ρ)))
    (((hf.self_of_nhds.inner ℝ ha.neg).const_mul 2).sub (he.const_mul (2*ρ)))
  simp only [inner_neg_left, neg_eq_zero] at ht hn
  simp only [h₀,inner_zero_left, real_inner_self_eq_norm_sq,
    inner_neg_left, Pi.neg_apply, inner_neg_right, neg_neg] at hq
  refine ⟨ht, ?_⟩
  rw [abs_of_nonpos (neg_nonneg.mp hn), le_div_iff₀ hρ]
  linarith


theorem differentiate_ray {X : Ambient n → Ambient n} {N : Ambient n}
    (hρ : 0 < ρ) (hs : ContDiffAt ℝ ∞ b u.val)
    (he : ∀ᶠ w in 𝓝 u.val, X w = z + b w • w)
    (hc : ∀ w, 0 ≤ ⟪X u.val - X w,N⟫ ∧
      2 * ρ * ⟪X u.val - X w,N⟫ ≤ ‖X u.val - X w‖ ^ 2)
    (v : Ambient n) :
    let d := fderiv ℝ b u.val v
    let a := fderiv ℝ (fderiv ℝ b) u.val v v
    b u.val * ⟪v,N⟫ + d * ⟪u.val,N⟫ = 0 ∧
      |2 * d * ⟪v,N⟫ + a * ⟪u.val,N⟫| ≤ ‖b u.val • v + d • u.val‖ ^ 2 / ρ := by
  let w := ray u v
  let d := fun s => fderiv ℝ b (w s) v
  have hw : w 0 = u.val := ray_zero u v
  have hd (s) : HasDerivAt w v s := by
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const v).const_add u.val
  have ht : Tendsto w (𝓝 0) (𝓝 u.val) := hw ▸ (hd 0).continuousAt
  have hb : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s => b (w s)) (d s) s := by
    filter_upwards [ht.eventually ((hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
      (by simp))] with s h
    exact (h.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hd s)
  let V := fun s => b (w s) • v + d s • w s
  have hv : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r => X (w r)) (V s) s := by
    filter_upwards [hb, (ht.eventually he).eventually_nhds] with s h hh
    exact (((h.smul (hd s)).const_add z).congr_of_eventuallyEq hh)
  have hd' : HasDerivAt d (fderiv ℝ (fderiv ℝ b) u.val v v) 0 := by
    have hh : ContDiffAt ℝ ∞ b (w 0) := hw.symm ▸ hs
    have hh' := (((hh.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hd 0)).clm_apply (hasDerivAt_const _ v)
    simpa only [map_zero, add_zero, hw] using! hh'
  have ha := (hb.self_of_nhds.smul_const v).add (hd'.smul (hd 0))
  have hh := acceleration hρ (X := fun r => X (w r))
    (fun s => by rw [hw]; exact hc (w s)) hv ha
  simp only [V, d, hw, inner_add_left, real_inner_smul_left] at hh
  exact ⟨hh.1, by rw [two_mul, add_mul, add_assoc]; exact hh.2⟩


def firstBound (D c : ℝ) := D * 2 / c
def secondBound (D c ρ : ℝ) :=
  ((D * 2 + firstBound D c)^2 / ρ + 2 * firstBound D c * 2) / c

theorem pointwise {X : Ambient n → Ambient n} {N : Directions n}
    (hρ : 0 < ρ) (hs : ContDiffAt ℝ ∞ b u.val)
    (he : ∀ᶠ w in 𝓝 u.val, X w = z + b w • w)
    (hc : ∀ w, 0 ≤ ⟪X u.val - X w,N.val⟫ ∧
      2 * ρ * ⟪X u.val - X w,N.val⟫ ≤ ‖X u.val - X w‖ ^ 2)
    (hc' : 0 < c) (hangle : c ≤ ⟪u.val,N.val⟫) (hb : |b u.val| ≤ D)
    (v : Ambient n) (hv : ‖v‖ ≤ 2) :
    |fderiv ℝ b u.val v| ≤ firstBound D c ∧
    |fderiv ℝ (fderiv ℝ b) u.val v v| ≤ secondBound D c ρ := by
  let d := fderiv ℝ b u.val v
  let a := fderiv ℝ (fderiv ℝ b) u.val v v
  obtain ⟨h₁,h₂⟩ := differentiate_ray hρ hs he hc v
  have hn : |⟪v,N.val⟫| ≤ 2 := (abs_real_inner_le_norm _ _).trans (by simpa using hv)
  have bd := (abs_nonneg _).trans hb
  have hd : |d| ≤ firstBound D c := by
    refine (le_div_iff₀ hc').mpr ((mul_le_mul_of_nonneg_left hangle (abs_nonneg _)).trans ?_)
    rw [← abs_of_pos (hc'.trans_le hangle), ← abs_mul, eq_neg_of_add_eq_zero_right h₁,
      abs_neg, abs_mul]
    exact mul_le_mul hb hn (abs_nonneg _) bd
  have hV : ‖b u.val • v + d • u.val‖ ≤ D * 2 + firstBound D c := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul hb hv (norm_nonneg _) bd) hd
  refine ⟨hd, (le_div_iff₀ hc').mpr ((mul_le_mul_of_nonneg_left hangle
    (abs_nonneg _)).trans ?_)⟩
  rw [← abs_of_pos (hc'.trans_le hangle), ← abs_mul]
  have h₃ : |2 * d * ⟪v,N.val⟫| ≤ 2 * firstBound D c * 2 := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hd zero_le_two) hn (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hd))
  have h₄ := abs_sub (2*d*⟪v,N.val⟫ + a*⟪u.val,N.val⟫) (2*d*⟪v,N.val⟫)
  rw [add_sub_cancel_left] at h₄
  exact h₄.trans (add_le_add (h₂.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hV 2) hρ.le)) h₃)

theorem bilinear_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (h : ∀ x y, B x y = B y x)
    {C : ℝ} (hC : 0 ≤ C) (hdiag : ∀ x, ‖x‖ ≤ 2 → |B x x| ≤ C) : ‖B‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro x hx
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro y hy
  have ha := abs_le.mp (hdiag (x+y) ((norm_add_le x y).trans (by rw [hx,hy,one_add_one_eq_two])))
  have hb := abs_le.mp (hdiag (x-y) ((norm_sub_le x y).trans (by rw [hx,hy,one_add_one_eq_two])))
  simp only [map_add, map_sub, add_apply, sub_apply,
    h y x] at ha hb
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith


variable {k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {t : ℝ}
    {I : Set ℝ} {δ ε U : ℝ}

def coefficient (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (w : Ambient n) :=
  radius W z t w / ‖w‖

theorem Regular.coeff (h : Regular W z t) (u : Directions n) :
    ContDiffAt ℝ ∞ (coefficient W z t) u.val :=
  (h.spatial u).div (contDiffAt_norm ℝ (tube_ne (tube_sphere n u.prop))) (by simp)

theorem Regular.position_ray (h : Regular W z t) (u : Directions n) :
    ∀ᶠ w in 𝓝 u.val, (W t).X (label W z t (directionOf w)) =
      z + coefficient W z t w • w := by
  filter_upwards [eventually_ne_nhds (tube_ne (tube_sphere n u.prop))] with w hw
  rw [h.radial, coefficient, radius, direction_unit, radius, div_eq_mul_inv,
    mul_smul]
  congr 2
  rw [directionOf, dite_eq_right hw]
  rfl

theorem Regular.bounds (h : Regular W z t) (hD : 0 < D) (hρ : 0 < ρ) (hc : 0 < c)
    (hd : ∀ y, ‖(W t).X y - z‖ ≤ D)
    (ha : ∀ u : Directions n, c ≤ ⟪u.val, ((W t).ν (label W z t u)).val⟫)
    (hch : ∀ y x,
      0 ≤ ⟪(W t).X y - (W t).X x, ((W t).ν y).val⟫ ∧
      2 * ρ * ⟪(W t).X y - (W t).X x, ((W t).ν y).val⟫ ≤ ‖(W t).X y - (W t).X x‖ ^ 2)
    (u : Directions n) :
    let b := coefficient W z t
    ‖b u.val‖ ≤ D ∧ ‖fderiv ℝ b u.val‖ ≤ firstBound D c ∧
    ‖fderiv ℝ (fderiv ℝ b) u.val‖ ≤ secondBound D c ρ := by
  have hb : |coefficient W z t u.val| ≤ D := by
    rw [coefficient, norm_eq_of_mem_sphere, div_one, abs_of_pos (h.positive _)]
    exact hd _
  have hp := pointwise hρ (h.coeff u) (h.position_ray u)
    (fun w => hch _ _) hc (by rw [direction_unit]; exact ha u) hb
  refine ⟨by rwa [Real.norm_eq_abs], ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by unfold firstBound; positivity)
    intro x hx
    rw [Real.norm_eq_abs]
    exact (hp x (hx.trans_le one_le_two)).1
  · exact bilinear_bound ((h.coeff u).isSymmSndFDerivAt (by simp))
      (by unfold secondBound firstBound; positivity) (fun x hx => (hp x hx).2)


theorem regular_of_ball (hw : SolvesAt k φ W t) (hδ : 0 < δ)
    (hz : closedBall z (2 * δ) ⊆ body (W t)) : Regular W z t :=
  hw.radial (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (closedBall_mem_nhds z (mul_pos zero_lt_two hδ)) hz))

/-- The order two estimate is common to all the admissible centers. -/
theorem uniform_second (hk : 0 < k) (hkn : k ≤ n) (hδ : 0 < δ) (hD : 0 < D) (hε : 0 < ε)
    (hw : ∀ t ∈ I, SolvesAt k φ W t)
    (hd : ∀ t ∈ I, ∀ z ∈ body (W t), ∀ y, ‖(W t).X y - z‖ ≤ D)
    (hpin : ∀ t ∈ I, ∀ y i, ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i)
    (hu : ∀ t ∈ I, ∀ y, speedF k W t y ≤ U) :
    ∃ C : ℝ, ∀ t ∈ I, ∀ z, closedBall z (2 * δ) ⊆ body (W t) →
      ∀ j ≤ 2, ∀ y : Directions n, ‖iteratedFDeriv ℝ j (radius W z t) y.val‖ ≤ C := by
  let J := {t | t ∈ I ∧ ∃ z, closedBall z (2 * δ) ⊆ body (W t)}
  obtain ⟨ρ, hρ, hch⟩ := uniform_chord (I := J) hk hkn hδ hε
    (fun t ht => hw t ht.1) (fun _ ht => ht.2)
    (fun t ht => hpin t ht.1) (fun t ht => hu t ht.1)
  let A := {p : ℝ × Ambient n // p.1 ∈ I ∧ closedBall p.2 (2 * δ) ⊆ body (W p.1)}
  let b := fun i : A => coefficient W i.val.2 i.val.1
  let c := 2 * δ / D
  have hc : 0 < c := div_pos (mul_pos zero_lt_two hδ) hD
  have hr (i : A) := regular_of_ball (hw _ i.prop.1) hδ i.prop.2
  have bound (i : A) (u : Directions n) :
      ‖b i u.val‖ ≤ D ∧ ‖fderiv ℝ (b i) u.val‖ ≤ firstBound D c ∧
        ‖fderiv ℝ (fderiv ℝ (b i)) u.val‖ ≤ secondBound D c ρ := by
    have hh := hd _ i.prop.1 _ (i.prop.2 (mem_closedBall_self (by positivity)))
    exact (hr i).bounds hD hρ hc hh (cosine_lower (hr i) (hw _ i.prop.1) hδ hD i.prop.2 hh)
      (hch _ ⟨i.prop.1, _, i.prop.2⟩) u
  have hb : JetBound (sphere (0 : Ambient n) 1) b 2 := by
    refine ⟨fun i x hx => (hr i).coeff ⟨x,hx⟩, ?_⟩
    intro j hj
    match j with
    | 0 => exact ⟨D, fun i x hx => by
        rw [norm_iteratedFDeriv_zero]
        exact (bound i ⟨x,hx⟩).1⟩
    | 1 => exact ⟨firstBound D c, fun i x hx => by
        rw [norm_iteratedFDeriv_one]
        exact (bound i ⟨x,hx⟩).2.1⟩
    | 2 => exact ⟨secondBound D c ρ, fun i x hx => by
        rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
        exact (bound i ⟨x,hx⟩).2.2⟩
    | j+3 => omega
  have hn : JetBound (sphere (0 : Ambient n) 1) (fun _ : A => fun x => ‖x‖) 2 :=
    JetBound.fixed (isCompact_sphere _ _) Subset.rfl fun _ hx =>
      contDiffAt_norm ℝ (tube_ne (tube_sphere n hx))
  obtain ⟨C, _, hC⟩ := ((hb.pair hn).smooth_comp
    (show ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * p.2) from contDiff_fst.mul contDiff_snd)).uniform
  refine ⟨C, fun t ht z hz j hj y => ?_⟩
  have he : radius W z t =ᶠ[𝓝 y.val] fun w => coefficient W z t w * ‖w‖ := by
    filter_upwards [eventually_ne_nhds (tube_ne (tube_sphere n y.prop))] with w hw
    exact (div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)).symm
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hC j hj ⟨(t,z), ht,hz⟩ _ y.prop

end ChristoffelMinkowski.Continuation.Radial
