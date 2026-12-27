module

public import ChristoffelMinkowski.LocalFlow
public import ChristoffelMinkowski.SupportCriterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the original parametrization from the support functions

A common positive lower bound on the principal radii gives an interior
tangent ball at every point. A second point of the same hypersurface lies
outside this ball. Consequently the normal component of the chord is
bounded by a constant times its squared length. The squared distance of
two points with the same initial label then satisfies Gronwall's inequality.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Real
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Continuation

open Spherical Homotopy

variable {n k : ℕ} {φ : Ambient n → ℝ} {a b T t ρ : ℝ} {W V : ℝ → Slice n}

namespace Label

variable {s : Directions n → ℝ} {x y : Ambient n} {u v : Directions n}

/-- Subtracting a ball of radius ρ leaves a nonnegative support Hessian. -/
theorem subtract_radius
    (hr : ∀ u, ∃ r, PrincipalRadii s u r ∧ ∀ i, ρ ≤ r i)
    (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
    ∃ r ≥ 0, HasRadius u v ho (fun w => s w - ρ) r := by
  obtain ⟨r, ⟨_, e, he⟩, h⟩ := hr u
  let w := tangentVector u v ho
  have hn : ‖w‖ = 1 := norm_eq_of_mem_sphere v
  obtain ⟨d, hd, hd'⟩ := he v ho
  refine ⟨(∑ i, r i * ⟪e i,w⟫ ^ 2) - ρ, sub_nonneg.mpr ?_, d, ?_, ?_⟩
  · calc
      ρ = ∑ i, ρ * ⟪e i,w⟫ ^ 2 := by rw [← Finset.mul_sum, e.sum_sq_inner_right, hn]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  · filter_upwards [hd] with r hdr
    exact hdr.sub_const ρ
  · rw [sub_sub_sub_cancel_right]
    exact hd'

/-- The supporting inequality for the ball with center x − ρu.
The width condition also covers the antipodal direction in dimension zero. -/
theorem tangent_ball
    (hr : ∀ w, ∃ r, PrincipalRadii s w r ∧ ∀ i, ρ ≤ r i)
    (hw : 2 * ρ ≤ s u + s (-u))
    (hx : ∀ w : Directions n, ⟪x,w.val⟫ ≤ s w) (hu : ⟪x,u.val⟫ = s u)
    (w : Directions n) : ⟪x - ρ • u.val,w.val⟫ + ρ ≤ s w := by
  rcases Approximation.circle_or_parallel u w with rfl | rfl | ⟨v, ho, θ, hθ, rfl⟩
  · simp [inner_sub_left, real_inner_smul_left, hu]
  · rw [coe_neg_sphere, inner_neg_right, inner_sub_left, real_inner_smul_left, hu,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
    linarith
  let g := fun t => s (circle u v ho t) - ρ
  have hg := Approximation.radius_along_circle (subtract_radius hr) u v ho
  have h0 : circle u v ho 0 = u := Subtype.ext (by simp [circle])
  let p := fun t => ⟪x,(circle u v ho t).val⟫ - ρ
  have hp : HasDerivAt p ⟪x,v.val⟫ 0 := by
    have hc : HasDerivAt (fun t => (circle u v ho t).val) v.val 0 := by
      simpa [circle] using!
        (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
    simpa only [inner_zero_left, add_zero] using!
      (((hasDerivAt_const (0 : ℝ) x).inner ℝ hc).sub_const ρ)
  have he : deriv g 0 = ⟪x,v.val⟫ := by
    have hm : IsLocalMin (fun r => g r - p r) 0 := by
      refine Eventually.of_forall fun r => ?_
      simp only [g, p, h0, hu, sub_self]
      exact sub_nonneg.mpr (sub_le_sub_right (hx _) _)
    exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero ((hg 0).1.sub hp))
  have hi := Approximation.comparison (g := g) hθ hg
  rw [he] at hi
  simp only [g, h0] at hi
  change ⟪x - ρ • u.val, cos θ • u.val + sin θ • v.val⟫ + ρ ≤ _
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow, hu, ho]
  linarith only [hi]

/-- At another supporting point y the distance to the center of the
interior tangent ball is at least ρ. -/
theorem normal_chord (hρ : 0 < ρ)
    (hr : ∀ w, ∃ r, PrincipalRadii s w r ∧ ∀ i, ρ ≤ r i)
    (hw : 2 * ρ ≤ s u + s (-u))
    (hx : ∀ w : Directions n, ⟪x,w.val⟫ ≤ s w) (hu : ⟪x,u.val⟫ = s u)
    (hy : ∀ w : Directions n, ⟪y,w.val⟫ ≤ s w) (hv : ⟪y,v.val⟫ = s v) :
    0 ≤ ⟪x-y,u.val⟫ ∧ 2 * ρ * ⟪x-y,u.val⟫ ≤ ‖x-y‖ ^ 2 := by
  refine ⟨by rw [inner_sub_left, hu]; exact sub_nonneg.mpr (hy u), ?_⟩
  have hi := tangent_ball hr hw hx hu v
  have hd : ρ ≤ ‖y - (x - ρ • u.val)‖ := by
    calc
      _ ≤ ⟪y - (x - ρ • u.val),v.val⟫ := by rw [inner_sub_left, hv]; linarith only [hi]
      _ ≤ _ := by simpa using real_inner_le_norm (y - (x - ρ • u.val)) v.val
  rw [← norm_neg, neg_sub, sub_right_comm] at hd
  have h := pow_le_pow_left₀ hρ.le hd 2
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere, mul_one, sq_abs,
    real_inner_smul_right] at h
  linarith only [h]

theorem velocity_pairing (X Y : Slice n) (hX : Embedding.Outward X.X X.ν)
    (hY : Embedding.Outward Y.X Y.ν) (hs : Embedding.support X.X = Embedding.support Y.X)
    (hρ : 0 < ρ)
    (hr : ∀ u, ∃ r, PrincipalRadii (Embedding.support X.X) u r ∧ ∀ i, ρ ≤ r i)
    (hw : ∀ u, 2 * ρ ≤ Embedding.support X.X u + Embedding.support X.X (-u))
    (p : Directions n) (hd : X.D p = velocity k φ X p) :
    2 * ρ * ⟪X.X p - Y.X p,X.D p⟫ ≤ ‖X.D p‖ * ‖X.X p - Y.X p‖ ^ 2 := by
  have : Nonempty (Directions n) := ⟨p⟩
  have hx (u : Directions n) : ⟪X.X p,u.val⟫ ≤ Embedding.support X.X u :=
    (Embedding.support_max X.X u).2 (mem_range_self p)
  have hy (u : Directions n) : ⟪Y.X p,u.val⟫ ≤ Embedding.support X.X u :=
    hs.symm ▸ (Embedding.support_max Y.X u).2 (mem_range_self p)
  have hu := (Embedding.contact_value (hX.supporting p)).symm
  have hv : ⟪Y.X p,(Y.ν p).val⟫ = Embedding.support X.X (Y.ν p) := by
    rw [hs, Embedding.contact_value (hY.supporting p)]
  obtain ⟨h₀, h⟩ := normal_chord hρ hr (hw (X.ν p)) hx hu hy hv
  rw [hd, velocity, real_inner_smul_right, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, mul_left_comm]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (by positivity) h₀)).trans
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))

set_option maxHeartbeats 600000 in
/-- Width is positive uniformly on the compact time interval, by continuity
of the maximum of the linear functional on the moving embedding. -/
theorem width_lower (hW : SolvesOn k φ W a b) (ha : a ≤ T) (hTb : T < b) :
    ∃ d > 0, ∀ t ∈ Icc a T, ∀ u, 2 * d ≤ Embedding.support (W t).X u +
      Embedding.support (W t).X (-u) := by
  let I := ↥(Icc a T)
  have : Nonempty I := ⟨⟨a, le_rfl, ha⟩⟩
  have : Nonempty (Directions n) := directions_nonempty _
  have hx (s : I) := hW s.val ⟨s.property.1, s.property.2.trans_lt hTb⟩
  let S := fun p : I × Directions n => Embedding.support (W p.1.val).X p.2
  have hc : Continuous S := by
    have hr : Continuous (fun p : (I × Directions n) × Directions n => (W p.1.1.val).X p.2) := by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      exact ((hx p.1.1).regular.position p.2).comp
        (f := fun p : (I × Directions n) × Directions n => (p.1.1.val, p.2))
        ((continuous_subtypeVal.comp continuous_fst.fst).prodMk continuous_snd).continuousAt
    exact isCompact_univ.continuous_sSup
      (f := fun p : I × Directions n => fun y => ⟪(W p.1.val).X y,p.2.val⟫)
      (hr.inner (continuous_subtypeVal.comp continuous_fst.snd))
  have hw : Continuous (fun p : I × Directions n => S p + S (p.1,-p.2)) :=
    hc.add (hc.comp (continuous_fst.prodMk continuous_snd.neg))
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw.continuousOn
  refine ⟨(S p + S (p.1,-p.2)) / 2, half_pos ((hx p.1).outward.width p.2), ?_⟩
  intro t ht u
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact hp (mem_univ ((⟨t,ht⟩ : I),u))

theorem velocity_bound (hW : SolvesOn k φ W a b) (hTb : T < b) :
    ∃ M, ∀ t ∈ Icc a T, ∀ p, ‖(W t).D p‖ ≤ M := by
  have hc : ContinuousOn (fun p : ℝ × Directions n => (W p.1).D p.2) (Icc a T ×ˢ univ) :=
    fun p hp => ((hW p.1 ⟨hp.1.1, hp.1.2.trans_lt hTb⟩).regular.velocity p.2).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  exact ⟨M, fun t ht p => hM (t,p) ⟨ht,mem_univ _⟩⟩

/-- Gronwall's inequality in the zero initial value case. -/
theorem zero_solution {f d : ℝ → ℝ} {M : ℝ} (ha : a ≤ T)
    (h0 : f a = 0) (hn : ∀ t ∈ Icc a T, 0 ≤ f t)
    (hd : ∀ t ∈ Icc a T, HasDerivAt f (d t) t)
    (hb : ∀ t ∈ Icc a T, d t ≤ M * f t) :
    ∀ t ∈ Icc a T, f t = 0 := by
  let F := fun t => Real.exp (-M * t) * f t
  let D := fun t => Real.exp (-M * t) * (d t - M * f t)
  have hD (t) (ht : t ∈ Icc a T) : HasDerivAt F (D t) t := by
    apply ((((hasDerivAt_id' t).const_mul (-M)).exp).mul (hd t ht)).congr_deriv
    unfold D
    ring
  have hm : AntitoneOn F (Icc a T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc _ _)
      (fun r hr => (hD r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hD r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hb r (interior_subset hr))))
  intro t ht
  have h := hm (left_mem_Icc.mpr ha) ht ht.1
  unfold F at h
  rw [h0, mul_zero] at h
  exact le_antisymm (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) (hn t ht)

end Label

/-- For two solutions with the same support functions, the normal motion
determines each point of the original parametrization from its initial value.
The argument only uses a lower radius bound for the common supports. -/
theorem position_eq_of_support (hW : SolvesOn k φ W a b) (hV : SolvesOn k φ V a b)
    (h₀ : (W a).X = (V a).X) (hT : a < T) (hTb : T < b)
    (hs : ∀ t ∈ Icc a T, Embedding.support (W t).X = Embedding.support (V t).X)
    (hρ : 0 < ρ)
    (hr : ∀ t ∈ Icc a T, ∀ u, ∃ r, PrincipalRadii (Embedding.support (W t).X) u r ∧
      ∀ i, ρ ≤ r i) :
    ∀ t ∈ Icc a T, (W t).X = (V t).X := by
  obtain ⟨d, hd, hwidth⟩ := Label.width_lower hW hT.le hTb
  obtain ⟨M, hM⟩ := Label.velocity_bound hW hTb
  obtain ⟨N, hN⟩ := Label.velocity_bound hV hTb
  let δ := min ρ d
  have hδ : 0 < δ := lt_min hρ hd
  have hsub : Icc a T ⊆ Ico a b := fun _ h => ⟨h.1, h.2.trans_lt hTb⟩
  intro t ht
  apply ContinuousMap.ext
  intro p
  let Z := fun r => (W r).X p - (V r).X p
  let D := fun r => (W r).D p - (V r).D p
  let f := fun r => ⟪Z r,Z r⟫
  let g := fun r => 2 * ⟪Z r,D r⟫
  have hf (r) (h : r ∈ Icc a T) : HasDerivAt f (g r) r := by
    have hz : HasDerivAt Z (D r) r :=
      ((hW r (hsub h)).regular.derivative.self_of_nhds p).sub
        ((hV r (hsub h)).regular.derivative.self_of_nhds p)
    exact (hz.inner ℝ hz).congr_deriv (by rw [real_inner_comm (Z r) (D r), ← two_mul])
  have hg (r) (h : r ∈ Icc a T) : g r ≤ (M + N) / δ * f r := by
    have h₁ := hW r (hsub h)
    have h₂ := hV r (hsub h)
    have ha (u) : ∃ v, PrincipalRadii (Embedding.support (W r).X) u v ∧ ∀ i, δ ≤ v i := by
      obtain ⟨v, hv, hl⟩ := hr r h u
      exact ⟨v, hv, fun i => (min_le_left _ _).trans (hl i)⟩
    have hb (u) : 2 * δ ≤ Embedding.support (W r).X u + Embedding.support (W r).X (-u) :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
        (hwidth r h u)
    have hx := (Label.velocity_pairing (W r) (V r) h₁.outward h₂.outward (hs r h) hδ ha hb p
      (h₁.motion p)).trans (mul_le_mul_of_nonneg_right (hM r h p) (sq_nonneg _))
    rw [hs r h] at ha hb
    have hy := (Label.velocity_pairing (V r) (W r) h₂.outward h₁.outward (hs r h).symm hδ ha hb p
      (h₂.motion p)).trans (mul_le_mul_of_nonneg_right (hN r h p) (sq_nonneg _))
    rw [← neg_sub ((W r).X p) ((V r).X p), inner_neg_left, norm_neg] at hy
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    simp only [g, f, Z, D, real_inner_self_eq_norm_sq]
    rw [inner_sub_right]
    linarith only [hx, hy]
  have he := Label.zero_solution hT.le (f := f) (by simp [f, Z, h₀])
    (fun _ _ => real_inner_self_nonneg) hf hg t ht
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp he)

end ChristoffelMinkowski.Continuation
