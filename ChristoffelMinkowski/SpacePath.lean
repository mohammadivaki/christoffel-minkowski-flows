module

public import ChristoffelMinkowski.FiniteSupports
public import ChristoffelMinkowski.SupportModel
public import ChristoffelMinkowski.SupportLift
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating a path of support functions in the C² norm

The time derivatives of the first two spatial derivatives are the
corresponding derivatives of the normal speed. Strict differentiability
and compactness of the sphere give uniform convergence of the difference
quotients. At time zero we reflect the path through its initial value.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical.Space
open Continuation

section Partial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {t : ℝ} {x : E}

def dt (g : ℝ → E → F) (t : ℝ) (x : E) := fderiv ℝ g.uncurry (t, x) (1, 0)
def dx (g : ℝ → E → F) (t : ℝ) := fderiv ℝ (g t)

variable {g : ℝ → E → F}

theorem smooth_dx (h : ContDiffAt ℝ ∞ g.uncurry (t, x)) :
    ContDiffAt ℝ ∞ (dx g).uncurry (t, x) := by
  let G := fun (p : ℝ × E) y => g p.1 y
  have hc : ContDiffAt ℝ ∞ G.uncurry ((t, x), x) :=
    h.comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) ((t, x), x)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  exact ContDiffAt.fderiv (x₀ := (t, x)) (f := G) (g := Prod.snd)
    (m := ∞) hc contDiffAt_snd (by simp)

theorem smooth_dt (h : ContDiffAt ℝ ∞ g.uncurry (t, x)) :
    ContDiffAt ℝ ∞ (dt g).uncurry (t, x) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem has_dt (h : DifferentiableAt ℝ g.uncurry (t, x)) :
    HasDerivAt (fun r => g r x) (dt g t x) t :=
  h.hasFDerivAt.comp_hasDerivAt (f := fun r => (r, x)) t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))

theorem has_dx (h : DifferentiableAt ℝ g.uncurry (t, x)) (v : E) :
    dx g t x v = fderiv ℝ g.uncurry (t, x) (0, v) := by
  have hd := h.hasFDerivAt.comp (f := fun w => (t, w)) x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id _))
  exact DFunLike.congr_fun hd.fderiv v

/-- Equality of the two mixed derivatives with arbitrary normed target. -/
theorem dt_dx (h : ContDiffAt ℝ 2 g.uncurry (t, x)) :
    dt (dx g) t x = dx (dt g) t x := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdx : DifferentiableAt ℝ (dx g).uncurry (t, x) := by
    let G := fun (p : ℝ × E) y => g p.1 y
    have hc : ContDiffAt ℝ 2 G.uncurry ((t, x), x) :=
      h.comp (f := fun q : (ℝ × E) × E => (q.1.1, q.2)) ((t, x), x)
        ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    exact (ContDiffAt.fderiv (x₀ := (t, x)) (f := G) (g := Prod.snd)
      (m := 1) hc contDiffAt_snd (by norm_num)).differentiableAt one_ne_zero
  have hdt := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (1, (0 : E)) (t, x))
  ext v
  have ht := (has_dt (g := dx g) hdx).clm_apply (hasDerivAt_const _ v)
  have he : (fun r => dx g r x v) =ᶠ[𝓝 t]
      fun r => fderiv ℝ g.uncurry (r, x) (0, v) := by
    have ht' : Tendsto (fun r => (r, x)) (𝓝 t) (𝓝 (t, x)) := tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht'.eventually (h.eventually (by simp))] with r hr
    exact has_dx (g := g) (hr.differentiableAt (by norm_num)) v
  have hder := (hd.hasFDerivAt.comp_hasDerivAt (f := fun r => (r, x)) t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))).clm_apply (hasDerivAt_const _ (0, v))
  have hl := ht.unique (hder.congr_of_eventuallyEq he)
  simp only [map_zero, add_zero] at hl
  have hr := has_dx (g := dt g) hdt.differentiableAt v
  rw [hl, hr]
  change _ = fderiv ℝ (fun p => fderiv ℝ g.uncurry p (1, 0)) (t, x) (0, v)
  rw [hdt.fderiv]
  simpa using h.isSymmSndFDerivAt (by simp) (1, 0) (0, v)

theorem dt_dx_dx (h : ContDiffAt ℝ ∞ g.uncurry (t, x)) :
    dt (dx (dx g)) t x = dx (dx (dt g)) t x := by
  rw [dt_dx ((smooth_dx h).of_le (by simp))]
  have hh : ContDiffAt ℝ 2 g.uncurry (t, x) := h.of_le (by simp)
  have he : dt (dx g) t =ᶠ[𝓝 x] dx (dt g) t := by
    have ht : Tendsto (fun w => (t, w)) (𝓝 x) (𝓝 (t, x)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hh.eventually (by simp))] with w hw
    exact dt_dx hw
  exact he.fderiv_eq

/-- The uniform estimate for the difference quotients. The strict derivative
compares two evaluations with the same spatial coordinate. -/
theorem uniform_dt {K : Set E} (hK : IsCompact K)
    (h : ∀ x ∈ K, ContDiffAt ℝ ∞ g.uncurry (t, x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 t, ∀ w ∈ K, r ≠ t →
      dist ((r - t)⁻¹ • (g r w - g t w)) (dt g t w) < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  have hh := h x hx
  have hs := hh.hasStrictFDerivAt (hh.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hc : Tendsto (fun p : ℝ × E => (t, p.2)) (𝓝 (t, x)) (𝓝 (t, x)) :=
    tendsto_const_nhds.prodMk_nhds continuousAt_snd.tendsto
  have ht := (tendsto_id.prodMk_nhds hc).eventually (hs.isLittleO.bound (half_pos hε))
  have hd := (smooth_dt hh).continuousAt.tendsto.comp hc
  filter_upwards [ht, Metric.tendsto_nhds.mp hd _ (half_pos hε)] with p hp hp' hne
  let a := p.1 - t
  have ha : a ≠ 0 := sub_ne_zero.mpr hne
  have he : p - (t, p.2) = a • (1, (0 : E)) := by ext <;> simp [a]
  have hn : ‖p - (t, p.2)‖ = ‖a‖ := by rw [he, norm_smul]; simp [Prod.norm_def]
  change ‖g p.1 p.2 - g t p.2 - fderiv ℝ g.uncurry (t,x) (p - (t, p.2))‖ ≤
    ε / 2 * ‖p - (t, p.2)‖ at hp
  rw [hn, he, map_smul] at hp
  refine lt_of_le_of_lt (dist_triangle _ (dt g t x) _) ?_
  have h₁ : dist (a⁻¹ • (g p.1 p.2 - g t p.2)) (dt g t x) ≤ ε / 2 := by
    rw [dist_eq_norm, show a⁻¹ • (g p.1 p.2 - g t p.2) - dt g t x =
      a⁻¹ • (g p.1 p.2 - g t p.2 - a • dt g t x) by simp only [smul_sub, inv_smul_smul₀ ha],
      norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ha), mul_comm]
    exact hp
  have h₂ : dist (dt g t x) (dt g t p.2) < ε / 2 := (dist_comm _ _).trans_lt hp'
  exact (add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves ε)

/-- Reflect the path through its initial value for negative times.
The extension agrees to first order at zero. -/
def reflect (y : ℝ → F) (t : ℝ) : F :=
  if 0 ≤ t then y t else y 0 + (y 0 - y (-t))

omit [NormedSpace ℝ F] in
theorem reflect_eq (y : ℝ → F) (ht : 0 ≤ t) : reflect y t = y t := ite_eq_left ht

theorem reflect_deriv {y : ℝ → F} {v : F} (ht : 0 ≤ t)
    (h : HasDerivWithinAt y v (Ici 0) t) : HasDerivAt (reflect y) v t := by
  have hr : HasDerivWithinAt (reflect y) v (Ici 0) t :=
    h.congr (fun _ hw => reflect_eq y hw) (reflect_eq y ht)
  rcases ht.eq_or_lt with he | hp
  · subst t
    have hh : HasDerivWithinAt y v (Ici 0) (-(0 : ℝ)) := by simpa
    have hm : MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) :=
      fun _ hs => neg_nonneg.mpr hs
    have hd := hh.scomp (h := fun s : ℝ => -s) 0 (hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt hm
    have hl : HasDerivWithinAt (reflect y) v (Iic 0) 0 := by
      have hh' := ((hd.const_sub (y 0)).const_add (y 0))
      simp only [neg_smul, one_smul, neg_neg] at hh'
      refine hh'.congr (fun s hs => ?_) (by simp [reflect])
      rcases (show s ≤ 0 from hs).eq_or_lt with rfl | hs'
      · simp [reflect]
      · simp [reflect, hs'.not_ge]
    have hu := hl.union hr
    rw [Iic_union_Ici] at hu
    exact hu.hasDerivAt univ_mem
  · exact hr.hasDerivAt (Ici_mem_nhds hp)

theorem reflect_differentiable {y : ℝ → F} {v : F} (ht : 0 ≤ t)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[Ici (0 : ℝ) \ {t}] t,
      dist ((r - t)⁻¹ • (y r - y t)) v < ε) : DifferentiableAt ℝ (reflect y) t := by
  apply HasDerivAt.differentiableAt (f' := v)
  apply reflect_deriv ht
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  simpa only [slope_def_module] using h

end Partial

variable {n k : ℕ} {T t : ℝ} {g : ℝ → Ambient n → ℝ} {s : ℝ → C(Directions n, ℝ)}

theorem smooth_slice (h : ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val)) :
    Newton.Smooth (g t) := fun u =>
  (h u).comp (f := fun w => (t, w)) u.val (contDiffAt_const.prodMk contDiffAt_id)

/-- Differentiating homogeneity on the time interval identifies the
ambient extension of the derivative, including at the initial time. -/
theorem lift_dt (ht : t ∈ Ico 0 T)
    (he : ∀ r ∈ Ico 0 T, g r = extend (s r))
    (h : ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val)) :
    ∃ v : Space n, ∀ u : Directions n, extend (S n v) =ᶠ[𝓝 u.val] dt g t := by
  have hd : Newton.Smooth (dt g t) := smooth_slice (g := dt g) fun u => smooth_dt (h u)
  let d : C(Directions n, ℝ) := ⟨fun u => dt g t u.val,
    continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt.comp
      (f := Subtype.val) continuous_subtypeVal.continuousAt⟩
  have heq (u : Directions n) : extend d =ᶠ[𝓝 u.val] dt g t := by
    have hc : ContDiffAt ℝ 1 g.uncurry (t, u.val) := (h u).of_le (by simp)
    have hh : Tendsto (fun w => (t, w)) (𝓝 u.val) (𝓝 (t, u.val)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hh.eventually (hc.eventually (by simp))] with w hw
    obtain ⟨a, z, ha⟩ := extend_eval w
    have ha' (r : ℝ) (hr : r ∈ Ico 0 T) : g r w = a * g r z.val := by
      rw [he r hr, ha, extend_dir]
    rw [ha]
    have hz := (has_dt (g := g) ((h z).differentiableAt (by simp))).const_mul a
    have hw' := has_dt (g := g) (hw.differentiableAt one_ne_zero)
    refine (uniqueDiffOn_Ici 0 t ht.1).eq_deriv _ ?_ hw'.hasDerivWithinAt
    apply hz.hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
        with r hr hr'
      exact ha' _ ⟨hr, hr'⟩
    · exact ha' _ ht
  obtain ⟨v, hv⟩ := lift d (fun u => (hd u).congr_of_eventuallyEq (heq u))
  exact ⟨v, by rw [hv]; exact heq⟩

set_option maxHeartbeats 400000 in
/-- Uniform convergence of the difference quotients of all three
coordinates gives the derivative in the norm of the space. -/
theorem derivative_within {y : ℝ → Space n} {v : Space n} (ht : t ∈ Ico 0 T)
    (hy : ∀ r ∈ Ico 0 T, extend (S n (y r)) = g r)
    (hv : ∀ u : Directions n, extend (S n v) =ᶠ[𝓝 u.val] dt g t)
    (h : ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[Ici (0 : ℝ) \ {t}] t,
      dist ((r - t)⁻¹ • (y r - y t)) v < ε := by
  intro ε hε
  have h₀ := uniform_dt (g := g) (t := t) (isCompact_sphere (0 : Ambient n) 1) (fun u hu => h ⟨u, hu⟩) hε
  have h₁ := uniform_dt (g := dx g) (t := t) (isCompact_sphere (0 : Ambient n) 1)
    (fun u hu => smooth_dx (h ⟨u, hu⟩)) hε
  have h₂ := uniform_dt (g := dx (dx g)) (t := t) (isCompact_sphere (0 : Ambient n) 1)
    (fun u hu => smooth_dx (smooth_dx (h ⟨u, hu⟩))) hε
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h₀, h₁, h₂, gt_mem_nhds ht.2] with r hr₀ hr₁ hr₂ hr hr'
  have hrT : r ∈ Ico 0 T := ⟨hr'.1, hr⟩
  have hn : r ≠ t := hr'.2
  rw [dist_eq, max_lt_iff, max_lt_iff]
  refine ⟨(ContinuousMap.dist_lt_iff hε).mpr fun u => ?_,
    (ContinuousMap.dist_lt_iff hε).mpr fun u => ?_,
    (ContinuousMap.dist_lt_iff hε).mpr fun u => ?_⟩
  · change dist ((r - t)⁻¹ • (S n (y r) u - S n (y t) u)) (S n v u) < ε
    rw [← extend_dir (S n (y r)),
      ← extend_dir (S n (y t)), ← extend_dir (S n v), hy r hrT, hy t ht,
      (hv u).self_of_nhds]
    exact hr₀ _ u.prop hn
  · change dist ((r - t)⁻¹ • (first n (y r) u - first n (y t) u)) (first n v u) < ε
    rw [first_apply, first_apply, first_apply,
      hy r hrT, hy t ht, (hv u).fderiv_eq]
    have hh := hr₁ _ u.prop hn
    rw [dt_dx ((h u).of_le (by simp))] at hh
    exact hh
  · change dist ((r - t)⁻¹ • (second n (y r) u - second n (y t) u)) (second n v u) < ε
    rw [second_apply, second_apply, second_apply,
      hy r hrT, hy t ht, ((hv u).fderiv (𝕜 := ℝ)).fderiv_eq]
    have hh := hr₂ _ u.prop hn
    rw [dt_dx_dx (h u)] at hh
    exact hh

set_option maxHeartbeats 400000 in
theorem lift_path (he : ∀ r ∈ Ico 0 T, g r = extend (s r))
    (h : ∀ r ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (r, u.val)) :
    ∃ x : ℝ → Space n, (∀ t ∈ Ico 0 T, DifferentiableAt ℝ x t) ∧
      ∀ t ∈ Ico 0 T, S n (x t) = s t := by
  have hs (r : ℝ) (hr : r ∈ Ico 0 T) : Newton.Smooth (extend (s r)) := by
    rw [← he r hr]
    exact smooth_slice (h r hr)
  let y (r : ℝ) : Space n := if hr : r ∈ Ico 0 T then (lift (s r) (hs r hr)).choose else 0
  have hy (r : ℝ) (hr : r ∈ Ico 0 T) : S n (y r) = s r := by
    rw [show y r = (lift (s r) (hs r hr)).choose from dite_eq_left hr]
    exact (lift _ (hs r hr)).choose_spec
  refine ⟨reflect y, ?_, fun t ht => by rw [reflect_eq y ht.1, hy t ht]⟩
  intro t ht
  obtain ⟨v, hv⟩ := lift_dt ht he (h t ht)
  have he' (r : ℝ) (hr : r ∈ Ico 0 T) : extend (S n (y r)) = g r := by
    rw [hy r hr, he r hr]
  exact reflect_differentiable (F := Space n) (y := y) (v := v) ht.1
    (derivative_within ht he' hv (h t ht))

/-- Smoothness of the homogeneous extensions in space and time suffices
for differentiability of the path in the C² norm. -/
theorem finiteSupports {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    (hk : 0 < k) (_hw : SolvesOn k φ W 0 T)
    (hi : ∀ t ∈ Ico 0 T, (interior (Continuation.body (W t))).Nonempty)
    (hg : ∃ g : ℝ → Ambient n → ℝ,
      (∀ t ∈ Ico 0 T, g t = extend (Embedding.support (W t).X)) ∧
      (∀ t ∈ Ico 0 T, ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t, u.val))) :
    Nonempty (FiniteSupports (model n k hk) W T) := by
  obtain ⟨g, he, h⟩ := hg
  obtain ⟨x, hx, hr⟩ := lift_path (s := fun t => Embedding.support (W t).X) he h
  refine ⟨⟨x, hx, hr, ?_, fun t _ => smooth ((model n k hk).center (x t))⟩⟩
  intro t ht
  change (interior (Approximation.body (S n (x t)))).Nonempty
  rw [hr t ht]
  exact hi t ht

end ChristoffelMinkowski.Spherical.Space
