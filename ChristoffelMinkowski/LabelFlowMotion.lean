module

public import ChristoffelMinkowski.LabelFlowField
public import ChristoffelMinkowski.LabelFlowODE
public import ChristoffelMinkowski.TimeShift

/-!
# The normal motion with the original labels

Starting from the initial normal map, we solve the tangential equation
and evaluate the inverse Gauss map along its trajectories. The derivative
of the resulting embedding is the prescribed normal velocity.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}
open Space
variable {a : ℝ} {Y : ℝ → Ambient n → Ambient n}

/-- Restriction to the unit sphere at all times at which it is continuous.
Outside this set a total extension is used. -/
def restrictPosition (F : Ambient n → Ambient n) : C(Directions n, Ambient n) := by
  classical
  exact if h : Continuous (fun u : Directions n => F u.val) then ⟨_,h⟩ else 0

theorem near_sphere (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ Y.uncurry (t,u.val)) :
    ∀ᶠ r in 𝓝 t, ∀ u : Directions n, DifferentiableAt ℝ Y.uncurry (r,u.val) := by
  have he : ∀ᶠ r in 𝓝 t, ∀ x ∈ sphere (0 : Ambient n) 1,
      DifferentiableAt ℝ Y.uncurry (r,x) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    filter_upwards [((hs ⟨x,hx⟩).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually
      (by simp)] with p hp
    exact hp.differentiableAt one_ne_zero
  exact he.mono fun r hr u => hr u.val u.prop

theorem near_position (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ Y.uncurry (t,u.val)) :
    ∀ᶠ r in 𝓝 t, ∀ u : Directions n, restrictPosition (Y r) u = Y r u.val := by
  filter_upwards [near_sphere hs] with r hr u
  have hc : Continuous (fun u : Directions n => Y r u.val) :=
    continuous_iff_continuousAt.mpr fun w => (hr w).continuousAt.comp
      (f := fun w : Directions n => (r,w.val)) (continuous_const.prodMk
        continuous_subtypeVal).continuousAt
  rw [restrictPosition,dite_eq_left hc]
  rfl

theorem regular_position (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ Y.uncurry (t,u.val)) :
    Embedding.RegularAt (fun r => restrictPosition (Y r)) (fun r u => dt Y r u.val) t := by
  have he := near_position hs
  let f := fun p : ℝ × Directions n => (p.1,p.2.val)
  have hc : Continuous f := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  refine ⟨?_,fun u => (smooth_dt (hs u)).continuousAt.comp (x := (t,u)) (f := f) hc.continuousAt,?_⟩
  · intro u
    apply ((hs u).continuousAt.comp (x := (t,u)) (f := f) hc.continuousAt).congr
    filter_upwards [(continuous_fst.tendsto (t,u)).eventually he] with p hp
    exact (hp p.2).symm
  · filter_upwards [near_sphere hs,he.eventually_nhds] with r hr he' u
    exact (has_dt (hr u)).congr_of_eventuallyEq (he'.mono fun q hq => hq u)

/-- The map M is an ambient extension of the moving normals ν. -/
structure Parameters (s : ℝ → Ambient n → ℝ) (Z : Slice n) (a : ℝ)
    (M : ℝ → Ambient n → Ambient n) (ν : ℝ → Directions n → Directions n) : Prop where
  start : ∀ y, ν 0 y = Z.ν y
  labels : ∀ t ∈ Icc 0 a, Labels (M t) (ν t)
  smooth : ∀ t ∈ Icc 0 a, ∀ y : Directions n, ContDiffAt ℝ ∞ M.uncurry (t,y.val)
  equation : ∀ t ∈ Icc 0 a, ∀ y : Directions n,
    HasDerivAt (fun r => M r y.val) (field s t (ν t y).val) t

theorem ScalarSolution.parameters (h : ScalarSolution k φ Z T z s) (hT : 0 < T)
    (ha : a < T) (ho : Embedding.Outward Z.X Z.ν) (hi : Function.Injective Z.X)
    (hs : Immersed Z.X) : ∃ M ν, Parameters s Z a M ν := by
  let f := fun w => (Z.ν (directionOf w)).val
  have hf : Labels f Z.ν := h.initial_labels hT ho hi hs
  have hc : ∀ t ∈ Icc 0 a, ∀ u : Directions n,
      ContDiffAt ℝ ∞ (field s).uncurry (t,u.val) :=
    fun t ht => h.field_smooth ⟨ht.1,ht.2.trans_lt ha⟩
  obtain ⟨A⟩ := cutoff_exists (field_tangent s) hc 0
  refine ⟨fun t => A.flow 0 t ∘ f, fun t => A.sphereFlow 0 t ∘ Z.ν, ?_, ?_, ?_, ?_⟩
  · intro y
    exact Subtype.ext (A.start _ _)
  · intro t ht
    exact hf.comp (A.labels hc (field_tangent s) ht)
  · intro t ht y
    have hg : ContDiffAt ℝ ∞ (A.flow 0).uncurry (t,f y.val) := by
      rw [hf.value]
      exact A.smooth_at hc (field_tangent s) ht _
    exact hg.comp (f := fun p : ℝ × Ambient n => (p.1, f p.2)) (t,y.val)
      (contDiffAt_fst.prodMk ((hf.smooth y).comp (f := Prod.snd) (t,y.val) contDiffAt_snd))
  · intro t ht y
    change HasDerivAt (fun r => A.flow 0 r (f y.val)) _ t
    rw [hf.value]
    exact A.solves ht (Z.ν y)

variable {M : ℝ → Ambient n → Ambient n} {ν : ℝ → Directions n → Directions n}

def embedding (z : Ambient n) (s : ℝ → Ambient n → ℝ)
    (M : ℝ → Ambient n → Ambient n) (t : ℝ) (x : Ambient n) :=
  z + G s t (M t x)

theorem Parameters.smooth_embedding (P : Parameters s Z a M ν)
    (h : ScalarSolution k φ Z T z s) (ha : a < T) (ht : t ∈ Icc 0 a)
    (y : Directions n) : ContDiffAt ℝ ∞ (embedding z s M).uncurry (t,y.val) := by
  have hg : ContDiffAt ℝ ∞ (G s).uncurry (t,M t y.val) := by
    rw [(P.labels t ht).value]
    exact h.smooth_G ⟨ht.1,ht.2.trans_lt ha⟩ _
  exact contDiffAt_const.add (hg.comp (f := fun p : ℝ × Ambient n => (p.1,M.uncurry p))
    (t,y.val) (contDiffAt_fst.prodMk (P.smooth t ht y)))

theorem Parameters.restriction (P : Parameters s Z a M ν)
    (h : ScalarSolution k φ Z T z s) (ha : a < T) (ht : t ∈ Icc 0 a)
    {B : WeakLimit.Support (Ambient n) n} (he : B.s = s t) (y : Directions n) :
    restrictPosition (embedding z s M t) y = z + B.embedding (ν t y) := by
  rw [(near_position (P.smooth_embedding h ha ht)).self_of_nhds y,embedding,
    (P.labels t ht).value,gauss_eq he]
  rfl

theorem Parameters.velocity (P : Parameters s Z a M ν)
    (h : ScalarSolution k φ Z T z s) (ha : a < T) (ht : t ∈ Icc 0 a)
    (y : Directions n) :
    dt (embedding z s M) t y.val =
      speed (area n) k (Newton.density k (s t)) (fun v => φ v.val) (ν t y) • (ν t y).val := by
  have ht' : t ∈ Ico 0 T := ⟨ht.1,ht.2.trans_lt ha⟩
  have hd := h.along ht' (γ := fun r => M r y.val) ((P.labels t ht).value y)
    (P.equation t ht y)
  have he := (has_dt ((h.smooth t ht' (ν t y)).differentiableAt (by simp))).unique
    (h.equation t ht' (ν t y))
  rw [he] at hd
  exact (has_dt ((P.smooth_embedding h ha ht y).differentiableAt (by simp))).unique hd

/-- On every compact forward interval of the scalar solution we obtain a
solution of the normal motion that starts from the original embedding. -/
theorem ScalarSolution.lift (h : ScalarSolution k φ Z T z s) (hkn : k ≤ n)
    (ha₀ : 0 ≤ a) (ha : a < T) (ho : Embedding.Outward Z.X Z.ν)
    (hi : Function.Injective Z.X) (hs : Immersed Z.X) :
    ∃ W : ℝ → Slice n, Z.X = (W 0).X ∧ ∀ t ∈ Icc 0 a, SolvesAt k φ W t := by
  have hT := ha₀.trans_lt ha
  obtain ⟨M,ν,P⟩ := h.parameters hT ha ho hi hs
  let Y := embedding z s M
  let X := fun t => restrictPosition (Y t)
  have hcurv (r : ℝ) :
      ∃ (κ : Directions n → Fin n → ℝ) (p : C(Directions n, ℝ)), r ∈ Icc 0 a →
        (∀ y, PrincipalRadii (Embedding.support (X r)) (ν r y) (fun i => (κ y i)⁻¹)) ∧
        Prescribed k (Embedding.support (X r)) p ∧ (∀ y, Monotone (κ y)) ∧
        ⇑p = Newton.density k (s r) := by
    by_cases hr : r ∈ Icc 0 a
    · obtain ⟨B,h₀,hB⟩ := h.model (t := r) ⟨hr.1,hr.2.trans_lt ha⟩
      obtain ⟨κ,p,hp⟩ := translated_curvature k hB (P.labels r hr).bijective
        (P.restriction h ha hr h₀)
      rw [h₀] at hp
      exact ⟨κ,p,fun _ => hp⟩
    · exact ⟨0,0,fun h => (hr h).elim⟩
  choose κ p hp using hcurv
  let W := fun r => (⟨X r,fun y => dt Y r y.val,ν r,κ r,p r⟩ : Slice n)
  refine ⟨W,?_,?_⟩
  · obtain ⟨B,h₀,hB⟩ := h.model (t := 0) ⟨le_rfl,hT⟩
    apply ContinuousMap.ext
    intro y
    change Z.X y = restrictPosition (embedding z s M 0) y
    rw [P.restriction h ha ⟨le_rfl,ha₀⟩ h₀, P.start, ← initial_gauss h hB h₀ ho,
      add_comm z, sub_add_cancel]
  · intro t ht
    obtain ⟨B,h₀,hB⟩ := h.model (t := t) ⟨ht.1,ht.2.trans_lt ha⟩
    have he := P.restriction h ha ht h₀
    obtain ⟨hout,hinj⟩ := translated_geometry hB (P.labels t ht).bijective he
    obtain ⟨hr,hp',hord,hden⟩ := hp t ht
    have hY := P.smooth_embedding h ha ht
    refine ⟨regular_position hY,hout,hr,hp',?_,hord,hinj,(P.labels t ht).immersion hB he,
      ⟨Y, (near_position hY).mono fun _ h' y => (h' y).symm, hY⟩⟩
    intro y
    have hv := P.velocity h ha ht y
    rw [← hden] at hv
    exact hv.trans (Embedding.normal_velocity_eq hkn hp' (hr y))

/-- The uniform scalar lifespan is independent of the starting time and
the original parametrization. We work on its first half. -/
theorem of_scalar (hkn : k ≤ n) (h : ScalarShortTime k φ) : ShortTime k φ := by
  intro δ D hδ hD K hK hpos B
  obtain ⟨T,hT,hs⟩ := h δ D hδ hD K hK hpos B
  refine ⟨T/2, half_pos hT, ?_⟩
  intro t Z hZ
  obtain ⟨z,s,he⟩ := hs Z hZ
  obtain ⟨W,h₀,hw⟩ := he.lift hkn (half_pos hT).le (half_lt_self hT)
    hZ.outward hZ.injective hZ.smooth
  refine ⟨fun r => W (r + -t),by simpa only [add_neg_cancel] using h₀,?_⟩
  intro r hr
  apply SolvesAt.shift
  exact hw _ ⟨by linarith [hr.1], by linarith [hr.2]⟩

end ChristoffelMinkowski.LabelFlow
