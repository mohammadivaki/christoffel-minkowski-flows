module

public import ChristoffelMinkowski.RadialSpeed
public import ChristoffelMinkowski.RadialSecond

/-!
# Compact families of radial graphs

On a closed interval of smooth existence the centers with a fixed
interior ball, the time and the direction range in a compact set.
The inverse function theorem with the center as a parameter bounds
all derivatives uniformly on this set.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Continuation.Radial

open Spherical
variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {t δ : ℝ}
    {z : Ambient n} {I : Set ℝ}

def centers (W : ℝ → Slice n) (I : Set ℝ) (δ : ℝ) : Set (Variables n) :=
  {p | p.2.1 ∈ I ∧ p.2.2 ∈ sphere (0 : Ambient n) 1 ∧ closedBall p.1 (2 * δ) ⊆ body (W p.2.1)}

theorem compact_centers (hi : IsCompact I) (hw : ∀ t ∈ I, SolvesAt k φ W t) (hδ : 0 < δ) :
    IsCompact (centers W I δ) := by
  let f (p : ℝ × Directions n) := Embedding.support (W p.1).X p.2
  have hc : ContinuousOn f (I ×ˢ univ) := by
    intro p hp
    have hh := ((hw p.1 hp.1).smooth_support p.2).continuousAt.comp
      (f := fun q : ℝ × Directions n => (q.1,q.2.val)) (x := p)
        (continuousAt_fst.prodMk (continuous_subtypeVal.comp continuous_snd).continuousAt)
    simpa only [f, Function.comp_def, extend_dir] using hh.continuousWithinAt (s := I ×ˢ univ)
  obtain ⟨D,hD⟩ := (hi.prod isCompact_univ).exists_bound_of_continuousOn hc
  let S := closedBall (0 : Ambient n) D ×ˢ I ×ˢ sphere (0 : Ambient n) 1
  have hs : IsCompact S := (isCompact_closedBall _ _).prod (hi.prod (isCompact_sphere _ _))
  have hsub : centers W I δ ⊆ S := by
    rintro ⟨z,t,x⟩ ⟨ht,hx,hz⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_,ht,hx⟩
    have h := hz (mem_closedBall_self (mul_pos zero_lt_two hδ).le) (directionOf z)
    have he : ⟪z,(directionOf z).val⟫ = ‖z‖ := by
      conv_lhs => lhs; rw [← norm_smul_directionOf z]
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]
    exact (he.symm.trans_le h).trans ((le_abs_self _).trans (hD (t,directionOf z) ⟨ht,trivial⟩))
  let C := fun u : Directions n => {p ∈ S | 2 * δ ≤ f (p.2.1,u) - ⟪p.1,u.val⟫}
  have hC (u : Directions n) : IsClosed (C u) := by
    apply hs.isClosed.isClosed_le continuousOn_const
    refine ContinuousOn.sub ?_ (continuous_fst.inner continuous_const).continuousOn
    exact hc.comp ((continuous_snd.fst.prodMk continuous_const).continuousOn)
      (fun p hp => ⟨hp.2.1,trivial⟩)
  have he : centers W I δ = S ∩ ⋂ u, C u := by
    ext p
    have hb := Curvature.closedBall_iff (s := Embedding.support (W p.2.1).X)
      (x₀ := p.1) (mul_pos zero_lt_two hδ).le (K := body (W p.2.1)) (fun _ => Iff.rfl)
    rw [mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨hsub h,fun u => ⟨hsub h,hb.mp h.2.2 u⟩⟩,
      fun h => ⟨h.1.2.1,h.1.2.2,hb.mpr fun u => (h.2 u).2⟩⟩
  rw [he]
  exact hs.inter_right (isClosed_iInter hC)

def centeredSpeed (k : ℕ) (W : ℝ → Slice n) (p : Variables n) :=
  Speed.U k W p.1 p.2.1 p.2.2

theorem smooth_centeredSpeed (hkn : k ≤ n) (hw : SolvesAt k φ W t)
    (h : Regular W z t) (u : Directions n) :
    ContDiffAt ℝ ∞ (centeredSpeed k W) (z,t,u.val) := by
  have hf := Speed.smooth_surface hkn hw (label W z t u)
  rw [← Speed.ray_position h] at hf
  have hp : ContDiffAt ℝ ∞ (fun p : Variables n => Speed.position W p.1 p.2.1 p.2.2)
      (z,t,u.val) :=
    contDiffAt_fst.add ((h.smooth_allRadii u).smul
      ((unit_smooth (tube_ne (tube_sphere n u.prop))).comp (f := fun p : Variables n => p.2.2)
        (z,t,u.val) contDiffAt_snd.snd))
  exact hf.comp (f := fun p : Variables n => (p.2.1,Speed.position W p.1 p.2.1 p.2.2)) _
    (contDiffAt_snd.fst.prodMk hp)


def centeredJet (W : ℝ → Slice n) (m : ℕ) (p : Variables n) :=
  iteratedFDeriv ℝ m (radius W p.1 p.2.1) p.2.2

theorem Regular.smooth_centeredJet (h : Regular W z t) (u : Directions n) (m : ℕ) :
    ContDiffAt ℝ ∞ (centeredJet W m) (z,t,u.val) := by
  induction m with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (Ambient n) ℝ).symm.contDiff.contDiffAt.comp
      (f := allRadii W) _ (h.smooth_allRadii u)
  | succ m ih =>
    let F (p : Variables n) (w : Ambient n) := centeredJet W m (p.1,p.2.1,w)
    let g (p : Variables n) := p.2.2
    have hc : ContDiffAt ℝ ∞ F.uncurry ((z,t,u.val), u.val) := ih.comp
      (f := fun q : Variables n × Ambient n => (q.1.1,q.1.2.1,q.2)) ((z,t,u.val), u.val)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
    have hd := ContDiffAt.fderiv (x₀ := (z,t,u.val)) (f := F) (g := g)
      (m := ∞) hc contDiffAt_snd.snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => Ambient n) ℝ).symm.contDiff.contDiffAt.comp
      (f := fun p => fderiv ℝ (F p) (g p)) _ hd

theorem centered_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hi : IsCompact I) (hw : ∀ t ∈ I, SolvesAt k φ W t) (hδ : 0 < δ)
    {f : Variables n → E} (hf : ∀ z t, Regular W z t → SolvesAt k φ W t →
      ∀ u : Directions n, ContDiffAt ℝ ∞ f (z,t,u.val)) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ p ∈ centers W I δ, ‖f p‖ ≤ B) ∧
      ∀ p ∈ centers W I δ, ∀ q ∈ centers W I δ, dist (f p) (f q) ≤ B * dist p q := by
  have hc := compact_centers hi hw hδ
  have hs : ∀ p ∈ centers W I δ, ContDiffAt ℝ 1 f p := by
    rintro ⟨z,t,x⟩ ⟨ht,hx,hz⟩
    exact (hf z t (regular_of_ball (hw t ht) hδ hz) (hw t ht) ⟨x,hx⟩).of_le (by simp)
  have hl : LocallyLipschitzOn (centers W I δ) f := by
    intro x hx
    obtain ⟨K,s,hm,hk⟩ := (hs x hx).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (f := f) (s := centers W I δ) hc hl
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn (f := f)
    (fun x hx => (hs x hx).continuousAt.continuousWithinAt)
  refine ⟨max M K,K.coe_nonneg.trans (le_max_right _ _),
    fun p hp => (hM p hp).trans (le_max_left _ _),fun p hp q hq => ?_⟩
  exact (hK.dist_le_mul p hp q hq).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

theorem compact_jets (hi : IsCompact I) (hw : ∀ t ∈ I, SolvesAt k φ W t) (hδ : 0 < δ)
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ p ∈ centers W I δ, ‖centeredJet W m p‖ ≤ B) ∧
      ∀ p ∈ centers W I δ, ∀ q ∈ centers W I δ,
        dist (centeredJet W m p) (centeredJet W m q) ≤ B * dist p q :=
  centered_bounds hi hw hδ (fun _ _ h _ u => h.smooth_centeredJet u m)

theorem compact_speed (hkn : k ≤ n) (hi : IsCompact I) (hw : ∀ t ∈ I, SolvesAt k φ W t)
    (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ p ∈ centers W I δ, ‖centeredSpeed k W p‖ ≤ B) ∧
      ∀ p ∈ centers W I δ, ∀ q ∈ centers W I δ,
        dist (centeredSpeed k W p) (centeredSpeed k W q) ≤ B * dist p q :=
  centered_bounds hi hw hδ (fun _ _ h hw' => smooth_centeredSpeed hkn hw' h)

end ChristoffelMinkowski.Continuation.Radial
