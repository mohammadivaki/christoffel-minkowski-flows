module

public import ChristoffelMinkowski.Comparison
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Tactic.Linarith

/-!
# Normal velocity and the support function

The derivative of the maximum of a family of height functions is the common
velocity at the points of contact. The estimates are uniform in the direction
on the sphere. The parametrization of the supporting points need not be
differentiable in time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace ChristoffelMinkowski.Embedding

variable {U Y : Type*} [TopologicalSpace U] [TopologicalSpace Y]

section Envelope

variable {F D : ℝ → U → Y → ℝ} {M : ℝ → C(U, ℝ)} {V : C(U, ℝ)} {t : ℝ}

omit [TopologicalSpace Y] in
/-- Compare the difference quotient of the maximum with those of the two functions
that reach the maximum at the endpoints. -/
private theorem slope_bound {a b ε : ℝ} (hab : a < b) (u : U)
    (hm : ∀ r ∈ Icc a b, IsGreatest (range (F r u)) (M r u))
    (hd : ∀ r ∈ Icc a b, ∀ y, HasDerivAt (fun s => F s u y) (D r u y) r)
    (he : ∀ r ∈ Icc a b, ∀ s ∈ Icc a b, ∀ y, (∀ z, F r u z ≤ F r u y) →
      dist (D s u y) (V u) < ε) :
    dist (slope M a b u) (V u) < ε := by
  have ha := hm a (left_mem_Icc.mpr hab.le)
  have hb := hm b (right_mem_Icc.mpr hab.le)
  obtain ⟨x, hx⟩ := ha.1
  obtain ⟨y, hy⟩ := hb.1
  have hq (r) (hr : r ∈ Icc a b) (p) (hp : F r u p = M r u) :
      dist ((F b u p - F a u p) / (b - a)) (V u) < ε := by
    obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope (fun s => F s u p) (fun s => D s u p) hab
      (fun z hz => (hd z hz p).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Ioo_subset_Icc_self hz) p)
    rw [← h]
    exact he r hr s (Ioo_subset_Icc_self hs) p fun z =>
      ((hm r hr).2 (mem_range_self z)).trans_eq hp.symm
  have hl := hq a (left_mem_Icc.mpr hab.le) x hx
  have hu := hq b (right_mem_Icc.mpr hab.le) y hy
  rw [hx] at hl
  rw [hy] at hu
  have h₁ := div_le_div_of_nonneg_right
    (sub_le_sub_left (ha.2 (mem_range_self y)) (M b u)) (sub_nonneg.mpr hab.le)
  have h₂ := div_le_div_of_nonneg_right
    (sub_le_sub_right (hb.2 (mem_range_self x)) (M a u)) (sub_nonneg.mpr hab.le)
  rw [slope_def_module, smul_apply, sub_apply, smul_eq_mul, inv_mul_eq_div]
  rw [Real.dist_eq, abs_lt] at hl hu ⊢
  constructor <;> linarith

variable [CompactSpace U] [CompactSpace Y]

/-- At time t, all maximizing points for each u have the same derivative V(u).
Joint continuity at t suffices for differentiability in the uniform norm. -/
theorem envelope
    (hf : ∀ u y, ContinuousAt (fun p : ℝ × U × Y => F p.1 p.2.1 p.2.2) (t, u, y))
    (hc : ∀ u y, ContinuousAt (fun p : ℝ × U × Y => D p.1 p.2.1 p.2.2) (t, u, y))
    (hd : ∀ᶠ r in 𝓝 t, ∀ u y, HasDerivAt (fun s => F s u y) (D r u y) r)
    (hm : ∀ r u, IsGreatest (range (F r u)) (M r u))
    (hv : ∀ u y, (∀ z, F t u z ≤ F t u y) → D t u y = V u) :
    HasDerivAt M V t := by
  refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  have hnear : ∀ᶠ r : ℝ × ℝ in 𝓝 (t, t), ∀ p : U × Y, p ∈ univ →
      (∀ z, F r.1 p.1 z ≤ F r.1 p.1 p.2) → dist (D r.2 p.1 p.2) (V p.1) < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨u, y⟩ _
    by_cases h : ∀ z, F t u z ≤ F t u y
    · have hD : ContinuousAt (fun q : (ℝ × ℝ) × U × Y =>
          D q.1.2 q.2.1 q.2.2) ((t, t), u, y) :=
        (hc u y).comp (x := ((t, t), u, y)) (f := fun q : (ℝ × ℝ) × U × Y => (q.1.2, q.2))
          (continuous_fst.snd.prodMk continuous_snd).continuousAt
      have hV : ContinuousAt (fun q : (ℝ × ℝ) × U × Y => V q.2.1) ((t, t), u, y) :=
        (V.continuous.comp continuous_snd.fst).continuousAt
      have hclose := (hD.sub hV).tendsto
      change Tendsto (fun q : (ℝ × ℝ) × U × Y => D q.1.2 q.2.1 q.2.2 - V q.2.1)
        _ (𝓝 (D t u y - V u)) at hclose
      rw [hv u y h, sub_self] at hclose
      filter_upwards [Metric.tendsto_nhds.mp hclose ε hε] with q hq _
      simpa only [Real.dist_eq, sub_zero] using hq
    · push Not at h
      obtain ⟨z, hz⟩ := h
      have hF : ContinuousAt (fun q : (ℝ × ℝ) × U × Y =>
          F q.1.1 q.2.1 q.2.2) ((t, t), u, y) :=
        (hf u y).comp (x := ((t, t), u, y)) (f := fun q : (ℝ × ℝ) × U × Y => (q.1.1, q.2))
          (continuous_fst.fst.prodMk continuous_snd).continuousAt
      have hZ : ContinuousAt (fun q : (ℝ × ℝ) × U × Y =>
          F q.1.1 q.2.1 z) ((t, t), u, y) :=
        (hf u z).comp (x := ((t, t), u, y)) (f := fun q : (ℝ × ℝ) × U × Y => (q.1.1, q.2.1, z))
          (continuous_fst.fst.prodMk (continuous_snd.fst.prodMk continuous_const)).continuousAt
      filter_upwards [hF.eventually_lt hZ hz] with q hq hm'
      exact (hq.not_ge (hm' z)).elim
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨ρ, hρ, hd'⟩ := Metric.eventually_nhds_iff.mp hd
  let I := ball t (min δ ρ)
  have ht : t ∈ I := mem_ball_self (lt_min hδ hρ)
  have hbound {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b) :
      dist (slope M a b) V < ε := by
    have hsub := (convex_ball t (min δ ρ)).ordConnected.out ha hb
    have hdist {r : ℝ} (hr : r ∈ Icc a b) := lt_min_iff.mp (mem_ball.mp (hsub hr))
    refine (ContinuousMap.dist_lt_iff hε).mpr fun u => slope_bound (F := F) (D := D) hab u
      (fun r _ => hm r u) (fun r hr => hd' (hdist hr).2 u) ?_
    intro r hr s hs y hy
    exact he (y := (r, s)) (by rw [Prod.dist_eq]; exact max_lt (hdist hr).1 (hdist hs).1)
      (u, y) (mem_univ _) hy
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds t (lt_min hδ hρ)] with r hr hne
  rcases lt_or_gt_of_ne (show r ≠ t from hne) with h | h
  · rw [slope_comm]
    exact hbound hr ht h
  · exact hbound ht hr h

end Envelope

open Spherical

variable {n k : ℕ} [CompactSpace Y]

/-- Support function of the convex hull of the image of X. -/
def support (X : C(Y, Ambient n)) : C(Directions n, ℝ) :=
  ⟨fun u => sSup ((fun y => ⟪X y, u.val⟫) '' univ),
    isCompact_univ.continuous_sSup (f := fun u : Directions n => fun y => ⟪X y, u.val⟫)
      ((X.continuous.comp continuous_snd).inner (continuous_subtypeVal.comp continuous_fst))⟩

/-- A supporting point with outward normal u. -/
def Contact (X : C(Y, Ambient n)) (u : Directions n) (y : Y) : Prop :=
  ∀ z, ⟪X z, u.val⟫ ≤ ⟪X y, u.val⟫

variable [Nonempty Y]

theorem support_max (X : C(Y, Ambient n)) (u : Directions n) :
    IsGreatest (range fun y => ⟪X y, u.val⟫) (support X u) := by
  obtain ⟨y, _, he, h⟩ := isCompact_univ.exists_sSup_image_eq_and_ge univ_nonempty
    (X.continuous.inner (continuous_const (y := u.val)) (𝕜 := ℝ)).continuousOn
  change IsGreatest _ (sSup _)
  rw [he]
  refine ⟨mem_range_self y, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact h z (mem_univ _)

variable {X : ℝ → C(Y, Ambient n)} {D : ℝ → Y → Ambient n} {t : ℝ}
  {V : C(Directions n, ℝ)}

/-- The support function is differentiable in the uniform norm if the normal
component of the velocity agrees at every point with the same supporting normal. -/
theorem support_hasDerivAt
    (hx : ∀ y, ContinuousAt (fun p : ℝ × Y => X p.1 p.2) (t, y))
    (hc : ∀ y, ContinuousAt (fun p : ℝ × Y => D p.1 p.2) (t, y))
    (hd : ∀ᶠ r in 𝓝 t, ∀ y, HasDerivAt (fun s => X s y) (D r y) r)
    (hv : ∀ u y, Contact (X t) u y → ⟪D t y, u.val⟫ = V u) :
    HasDerivAt (fun r => support (X r)) V t := by
  refine envelope (F := fun r (u : Directions n) y => ⟪X r y, u.val⟫)
    (D := fun r (u : Directions n) y => ⟪D r y, u.val⟫)
    ?_ ?_ ?_ (fun r u => support_max (X r) u) hv
  · intro u y
    exact ((hx y).comp (x := (t, u, y)) (f := fun p : ℝ × Directions n × Y => (p.1, p.2.2))
      (continuous_fst.prodMk continuous_snd.snd).continuousAt).inner
      (continuous_subtypeVal.comp continuous_snd.fst).continuousAt
  · intro u y
    exact ((hc y).comp (x := (t, u, y)) (f := fun p : ℝ × Directions n × Y => (p.1, p.2.2))
      (continuous_fst.prodMk continuous_snd.snd).continuousAt).inner
      (continuous_subtypeVal.comp continuous_snd.fst).continuousAt
  · filter_upwards [hd] with r hr u y
    simpa using (hr y).inner ℝ (hasDerivAt_const r u.val)

omit [CompactSpace Y] [Nonempty Y] in
/-- If the support function is already differentiable, a single point of contact
suffices to determine the derivative in direction u. -/
theorem derivative_at_contact {s : ℝ → ℝ} {a : ℝ} {u : Directions n} {y : Y}
    (hs : HasDerivAt s a t) (hd : HasDerivAt (fun r => X r y) (D t y) t)
    (he : ⟪X t y, u.val⟫ = s t)
    (hle : ∀ᶠ r in 𝓝 t, ⟪X r y, u.val⟫ ≤ s r) :
    a = ⟪D t y, u.val⟫ := by
  have hm : IsLocalMax (fun r => ⟪X r y, u.val⟫ - s r) t := by
    filter_upwards [hle] with r hr
    rw [he, sub_self]
    exact sub_nonpos.mpr hr
  have h := hm.hasDerivAt_eq_zero ((hd.inner ℝ (hasDerivAt_const t u.val)).sub hs)
  exact (show ⟪D t y, u.val⟫ = a by simpa only [inner_zero_right, zero_add, sub_eq_zero] using h).symm

variable {p φ : Directions n → ℝ} {ν : Y → Directions n} {κ : Y → Fin n → ℝ}

section Velocity

/-- At each supporting normal the density is independent of the order of the
principal radii in the embedding. -/
theorem density_at_normal {s : Directions n → ℝ} {u : Directions n} {r : Fin n → ℝ}
    (hs : Prescribed k s p) (hr : PrincipalRadii s u r) : p u = pk k r := by
  obtain ⟨q, hq, he⟩ := hs u
  have hm : ∀ w, s w - s w ≤ s u - s u := by simp
  have eq : (fun i => q (Tuple.sort q i)) = fun i => r (Tuple.sort r i) := by
    funext j
    exact le_antisymm (by simpa using hq.compare hr hm j) (by simpa using hr.compare hq hm j)
  rw [← he, ← pk_perm k q (Tuple.sort q), eq, pk_perm]

/-- Equality of the vector velocities in (1.4) and (1.8). -/
theorem normal_velocity_eq {s : Directions n → ℝ} {u : Directions n} {c : Fin n → ℝ}
    (hkn : k ≤ n) (hs : Prescribed k s p)
    (hr : PrincipalRadii s u (fun i => (c i)⁻¹)) :
    speed (area n) k p φ u • u.val =
      (multiplier (area n) k p φ * φ u ^ (-(1 : ℝ) / k) - curvatureSpeed k c) • u.val := by
  have hc (i) : 0 < c i := inv_pos.mp (hr.1 i)
  unfold speed
  rw [density_at_normal hs hr, curvatureSpeed_eq hkn hc]

end Velocity

/-- Regularity of a parametrized hypersurface needed for the envelope argument.
Only a neighborhood of t is involved. -/
structure RegularAt (X : ℝ → C(Y, Ambient n)) (D : ℝ → Y → Ambient n) (t : ℝ) : Prop where
  position : ∀ y, ContinuousAt (fun p : ℝ × Y => X p.1 p.2) (t, y)
  velocity : ∀ y, ContinuousAt (fun p : ℝ × Y => D p.1 p.2) (t, y)
  derivative : ∀ᶠ r in 𝓝 t, ∀ y, HasDerivAt (fun s => X s y) (D r y) r

/-- The support function evolves by (1.4), uniformly in the normal direction. -/
theorem support_flow (h : RegularAt X D t) (hp : Positive p) (hφ : Positive φ)
    (hn : ∀ u y, Contact (X t) u y → ν y = u)
    (hmotion : ∀ y, D t y = speed (area n) k p φ (ν y) • (ν y).val) :
    HasDerivAt (fun r => support (X r))
      (⟨speed (area n) k p φ, speed_continuous (area n) k hp hφ⟩ : C(Directions n, ℝ)) t := by
  refine support_hasDerivAt h.position h.velocity h.derivative ?_
  intro u y hy
  rw [hmotion, hn u y hy, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere, one_pow, mul_one]
  rfl

/-- Pointwise version in a fixed direction, with the speed in curvature variables
at the points of the moving hypersurface. -/
theorem support_flow_curvature (hkn : k ≤ n) (h : RegularAt X D t)
    (hp : Positive p) (hφ : Positive φ)
    (hn : ∀ u y, Contact (X t) u y → ν y = u)
    (hs : Prescribed k (support (X t)) p)
    (hr : ∀ y, PrincipalRadii (support (X t)) (ν y) (fun i => (κ y i)⁻¹))
    (hmotion : ∀ y, D t y =
      (multiplier (area n) k p φ * φ (ν y) ^ (-(1 : ℝ) / k) - curvatureSpeed k (κ y)) • (ν y).val)
    (u : Directions n) :
    HasDerivAt (fun r => support (X r) u) (speed (area n) k p φ u) t := by
  have hd := support_flow (k := k) h hp hφ hn fun y =>
    (hmotion y).trans (normal_velocity_eq hkn hs (hr y)).symm
  exact (ContinuousMap.evalCLM ℝ u).hasFDerivAt.comp_hasDerivAt t hd

theorem contact_value {Z : C(Y, Ambient n)} {u : Directions n} {y : Y}
    (h : Contact Z u y) : support Z u = ⟪Z y, u.val⟫ := by
  refine (support_max Z u).unique ⟨mem_range_self y, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact h z

/-- An outward supporting unit normal. Every vector perpendicular to the normal
is the velocity of a curve in the hypersurface through the point of contact. -/
structure Outward (Z : C(Y, Ambient n)) (ν : Y → Directions n) : Prop where
  supporting : ∀ y, Contact Z (ν y) y
  width : ∀ u, 0 < support Z u + support Z (-u)
  tangent : ∀ y (w : Ambient n), ⟪(ν y).val, w⟫ = 0 →
    ∃ c : ℝ → Y, c 0 = y ∧ HasDerivAt (fun r => Z (c r)) w 0

/-- A supporting normal is perpendicular to every tangent vector. Positivity
of the width excludes the opposite orientation. -/
theorem Outward.unique {Z : C(Y, Ambient n)} (h : Outward Z ν)
    (u : Directions n) (y : Y) (hy : Contact Z u y) : ν y = u := by
  let a := ⟪(ν y).val, u.val⟫
  let w := u.val - a • (ν y).val
  have hw : ⟪(ν y).val, w⟫ = 0 := by
    unfold w a
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one, sub_self]
  obtain ⟨c, hc, hd⟩ := h.tangent y w hw
  have hm : IsLocalMax (fun r => ⟪Z (c r), u.val⟫) 0 :=
    Eventually.of_forall fun r => by simpa only [hc] using hy (c r)
  have hu : ⟪w, u.val⟫ = 0 := by
    simpa only [inner_zero_right, zero_add] using
      hm.hasDerivAt_eq_zero (hd.inner ℝ (hasDerivAt_const _ u.val))
  have hz : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [show ⟪w, w⟫ = ⟪w, u.val - a • (ν y).val⟫ from rfl, inner_sub_right,
      real_inner_smul_right, real_inner_comm (ν y).val w, hw, hu, mul_zero, sub_zero]
  have he : u.val = a • (ν y).val := sub_eq_zero.mp hz
  have hn : |a| = 1 := by
    have hh := congrArg norm he
    rw [norm_eq_of_mem_sphere, norm_smul, norm_eq_of_mem_sphere, Real.norm_eq_abs, mul_one] at hh
    exact hh.symm
  rcases (abs_eq zero_le_one).mp hn with ha | ha
  · rw [ha, one_smul] at he
    exact Subtype.ext he.symm
  · rw [ha, neg_one_smul] at he
    have hop : -u = ν y := Subtype.ext (by rw [coe_neg_sphere, he, neg_neg])
    have hpos := h.width u
    rw [hop, contact_value hy, contact_value (h.supporting y), he, inner_neg_right,
      neg_add_cancel] at hpos
    exact (lt_irrefl _ hpos).elim

/-- A path in the support function space of Lemma 4.1 inherits its time
derivative from the embedding. The derivative in the stronger norm,
homogeneity and symmetry of the first variation are separate assumptions. -/
theorem flowAt_of_embedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : E →L[ℝ] C(Directions n, ℝ)} {P : E → C(Directions n, ℝ)} {x : ℝ → E}
    (hkn : k ≤ n) (hφ : Positive φ) (h : RegularAt X D t) (hn : Outward (X t) ν)
    (hs : Prescribed k (support (X t)) (P (x t)))
    (hr : ∀ y, PrincipalRadii (support (X t)) (ν y) (fun i => (κ y i)⁻¹))
    (hmotion : ∀ y, D t y = (multiplier (area n) k (P (x t)) φ *
      φ (ν y) ^ (-(1 : ℝ) / k) - curvatureSpeed k (κ y)) • (ν y).val)
    (hx : DifferentiableAt ℝ x t) (ht : 0 ≤ t)
    (he : ∀ r, 0 ≤ r → S (x r) = support (X r))
    (hscale : ∀ a : ℝ, 0 < a → P (a • x t) = a ^ k • P (x t))
    (hlin : ∃ L, HasFDerivAt P L (x t) ∧ SymmetricVariation (area n) S L) :
    FlowAt (area n) k φ S P x t := by
  have hp : Positive (P (x t)) := by
    refine ⟨(P (x t)).continuous, fun u => ?_⟩
    obtain ⟨r, hr', he'⟩ := hs u
    exact he' ▸ pk_pos hkn hr'.1
  have hd := support_flow (k := k) h hp hφ hn.unique fun y =>
    (hmotion y).trans (normal_velocity_eq hkn hs (hr y)).symm
  have hS : HasDerivWithinAt (fun r => support (X r)) (S (deriv x t)) (Ici 0) t :=
    (S.hasFDerivAt.comp_hasDerivAt t hx.hasDerivAt).hasDerivWithinAt.congr_of_mem
      (fun r hr => (he r hr).symm) ht
  have heq := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ hS hd.hasDerivWithinAt
  exact ⟨hp, ⟨_, hx.hasDerivAt, fun u => DFunLike.congr_fun heq u⟩, hscale, hlin⟩

end ChristoffelMinkowski.Embedding
