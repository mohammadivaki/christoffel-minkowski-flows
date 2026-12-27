module

public import ChristoffelMinkowski.SupportRegularity
public import ChristoffelMinkowski.RadiusContinuity
import Mathlib.Tactic.Linarith

/-!
# Continuity of the ordered principal curvatures

At a fixed time the ordered principal radii vary continuously with the
normal. Adding a constant makes the support positive and adds the same
constant to each principal radius. To compare two times we keep the normal
fixed and use the uniform change of the support Hessian on unit tangent
vectors. This avoids choosing continuous principal frames.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Homotopy Continuation

variable {n : ℕ} {s z : C(Directions n, ℝ)} {u : Directions n}
    {r q : Fin n → ℝ}

/-- Spatial continuity, including for supports that take negative values. -/
theorem continuous_ordered_radii {R : Directions n → Fin n → ℝ}
    (hs : Newton.Smooth (extend s)) (hr : ∀ u, PrincipalRadii s u (R u))
    (ho : ∀ u, Monotone (R u)) : Continuous R := by
  let c := ‖s‖ + 1
  let B : WeakLimit.Support (Ambient n) n := {
    s := fun w => extend s w + c
    smooth := fun u => (hs u).add contDiffAt_const
    positive := by
      intro u
      rw [extend_dir]
      have h := s.norm_coe_le_norm u
      rw [Real.norm_eq_abs] at h
      unfold c
      linarith [(abs_le.mp h).1]
    radii := fun u i => R u i + c
    ordered := fun u _ _ h => add_le_add_left (ho u h) _
    principal := by
      intro u
      obtain ⟨e,he⟩ := (hr u).2
      refine ⟨e, fun v hv => ?_⟩
      have hn : ‖WeakLimit.tangent u v hv‖ = 1 := norm_eq_of_mem_sphere v
      simp only [extend_dir, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        e.sum_sq_inner_right, hn, one_pow, mul_one]
      obtain ⟨d,hd,hdd⟩ := he v hv
      refine ⟨d, ?_, hdd.congr_deriv (by rw [add_sub_add_right_eq_sub]; rfl)⟩
      filter_upwards [hd] with t ht
      exact ht.add_const c }
  have he : R = fun u => B.radii u - (fun _ => c) := by
    funext u i
    exact (add_sub_cancel_right _ _).symm
  rw [he]
  exact B.continuous_radii.sub continuous_const

/-- A compact range of principal curvatures does not require the curvatures
of the given parametrization to be listed in order. -/
theorem curvature_bounds {ν : Directions n → Directions n} {κ : Directions n → Fin n → ℝ}
    (hs : Newton.Smooth (extend s))
    (hr : ∀ y, PrincipalRadii s (ν y) (fun i => (κ y i)⁻¹))
    (ha : ∀ u, ∃ r, PrincipalRadii s u r) :
    ∃ c > 0, ∃ C : ℝ, ∀ y i, c ≤ κ y i ∧ κ y i ≤ C := by
  choose r h using ha
  let R := fun u => r u ∘ Tuple.sort (r u)
  have hc : Continuous R := continuous_ordered_radii hs
    (fun u => (h u).reorder (Tuple.sort _)) (fun _ => Tuple.monotone_sort _)
  let A := fun p : Directions n × Fin n => (R p.1 p.2)⁻¹
  have hp (u) (i) : 0 < R u i := (h u).1 _
  have hA : Continuous A := continuous_prod_of_discrete_right.mpr fun i =>
    ((continuous_apply i).comp hc).inv₀ (fun u => (hp u i).ne')
  obtain ⟨c,hc',hl⟩ := isCompact_univ.exists_forall_le' hA.continuousOn
    (fun p _ => inv_pos.mpr (hp p.1 p.2))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  refine ⟨c,hc',C,fun y i => ?_⟩
  let j := (Tuple.sort (fun i => (κ y i)⁻¹)).symm i
  have hm : ∀ w, s w - s w ≤ s (ν y) - s (ν y) := by simp
  have he : (κ y i)⁻¹ = R (ν y) j := by
    apply le_antisymm
    · simpa [j, R] using (hr y).compare (h _) hm j
    · simpa [j, R] using (h _).compare (hr y) hm j
  have he' : A (ν y,j) = κ y i := by simp only [A, ← he, inv_inv]
  rw [← he']
  exact ⟨hl _ trivial, (le_abs_self _).trans (hC _ trivial)⟩

theorem compact_curvatures {ν : Directions n → Directions n} {κ : Directions n → Fin n → ℝ}
    (hs : Newton.Smooth (extend s))
    (hr : ∀ y, PrincipalRadii s (ν y) (fun i => (κ y i)⁻¹))
    (ha : ∀ u, ∃ r, PrincipalRadii s u r) :
    ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧ ∀ y, κ y ∈ K := by
  obtain ⟨c,hc,C,h⟩ := curvature_bounds hs hr ha
  exact ⟨Icc (fun _ => c) (fun _ => C), isCompact_Icc, fun v hv i => hc.trans_le (hv.1 i),
    fun y => ⟨fun i => (h y i).1, fun i => (h y i).2⟩⟩

private theorem compare_forms {ε : ℝ}
    (hs : Newton.Smooth (extend s)) (hz : Newton.Smooth (extend z))
    (hr : PrincipalRadii s u r) (hq : PrincipalRadii z u q)
    (hor : Monotone r) (hoq : Monotone q)
    (h : ∀ v : Directions n, WeakLimit.radius (extend s) u v.val ≤
      WeakLimit.radius (extend z) u v.val + ε) (i : Fin n) : r i ≤ q i + ε := by
  obtain ⟨e,he⟩ := hr.2
  obtain ⟨f,hf⟩ := hq.2
  apply compare_diagonal e f hor hoq _ i
  intro w hw
  let v : Directions n := ⟨w.val, by rw [mem_sphere, dist_zero_right]; exact hw⟩
  have hv : ⟪u.val,v.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop
  have h₁ := WeakLimit.hasRadius_ambient u v hv (hs u)
  have h₂ := WeakLimit.hasRadius_ambient u v hv (hz u)
  simp only [extend_dir] at h₁ h₂
  have hh := h v
  rw [radius_unique h₁ (he v hv), radius_unique h₂ (hf v hv)] at hh
  exact hh

private theorem form_dist {ε : ℝ}
    (hs : Newton.Smooth (extend s)) (hz : Newton.Smooth (extend z))
    (hr : PrincipalRadii s u r) (hq : PrincipalRadii z u q)
    (hor : Monotone r) (hoq : Monotone q)
    (h : ∀ v : Directions n, dist (WeakLimit.radius (extend s) u v.val)
      (WeakLimit.radius (extend z) u v.val) ≤ ε) (i : Fin n) : dist (r i) (q i) ≤ ε := by
  have hh (v) := abs_le.mp (show |_ - _| ≤ ε by rw [← Real.dist_eq]; exact h v)
  have h₁ := compare_forms hs hz hr hq hor hoq
    (fun v => sub_le_iff_le_add'.mp (hh v).2) i
  have h₂ := compare_forms hz hs hq hr hoq hor
    (fun v => sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le.mpr (hh v).1)) i
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

private theorem uniform_radius_change {g : ℝ → Ambient n → ℝ} {t ε : ℝ} (hε : 0 < ε)
    (hs : ∀ u : Directions n, ContDiffAt ℝ ∞ g.uncurry (t,u.val)) :
    ∀ᶠ r in 𝓝 t, ∀ u v : Directions n, dist (WeakLimit.radius (g r) u v.val)
      (WeakLimit.radius (g t) u v.val) < ε := by
  let Q := fun (p : ℝ × Directions n × Directions n) =>
    WeakLimit.radius (g p.1) p.2.1 p.2.2.val
  suffices ∀ᶠ r in 𝓝 t, ∀ a ∈ (univ : Set (Directions n × Directions n)),
      dist (Q (r,a)) (Q (t,a)) < ε by
    exact this.mono fun _ hr u v => hr (u,v) trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro a _
  have hx : ContinuousAt (fun p : ℝ × Directions n × Directions n => (p.1, p.2.1.val)) (t,a) :=
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd.fst)).continuousAt
  have hu : ContinuousAt (fun p : ℝ × Directions n × Directions n => p.2.1.val) (t,a) :=
    (continuous_subtypeVal.comp continuous_snd.fst).continuousAt
  have hv : ContinuousAt (fun p : ℝ × Directions n × Directions n => p.2.2.val) (t,a) :=
    (continuous_subtypeVal.comp continuous_snd.snd).continuousAt
  have h₀ := hs a.1
  have h₁ := Newton.smooth_spatial_fderiv h₀
  have h₂ := Newton.smooth_spatial_fderiv (g := fun r => fderiv ℝ (g r)) h₁
  have hQ : ContinuousAt Q (t,a) :=
    ((((h₂.continuousAt.comp_of_eq hx rfl).clm_apply hv).clm_apply hv).sub
      ((h₁.continuousAt.comp_of_eq hx rfl).clm_apply hu)).add (h₀.continuousAt.comp_of_eq hx rfl)
  have hc : ContinuousAt (fun p : ℝ × Directions n × Directions n => Q (t,p.2)) (t,a) :=
    hQ.comp_of_eq (f := fun p : ℝ × Directions n × Directions n => (t,p.2))
      (continuous_const.prodMk continuous_snd).continuousAt rfl
  exact (hQ.tendsto.dist hc.tendsto).eventually (gt_mem_nhds (by simpa using hε))

end ChristoffelMinkowski.Spherical

namespace ChristoffelMinkowski.Continuation
open Spherical

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {T : ℝ}

private theorem smooth_slice {t : ℝ} (h : SolvesAt k φ W t) :
    Newton.Smooth (extend (Embedding.support (W t).X)) := fun u =>
  (h.smooth_support u).comp (f := fun w => (t,w)) u.val (contDiffAt_const.prodMk contDiffAt_id)

private theorem ordered_inverse {t : ℝ} (h : SolvesAt k φ W t) (y : Directions n) :
    Monotone ((fun i => ((W t).κ y i)⁻¹) ∘ Fin.revPerm) := by
  intro i j hij
  exact inv_anti₀ (inv_pos.mp ((h.radii y).1 j.rev)) (h.ordered y (Fin.rev_le_rev.mpr hij))

/-- The order on the principal curvatures reverses the order on the
principal radii. Continuity holds also at repeated curvatures. -/
theorem SolvesOn.continuous_curvatures (h : SolvesOn k φ W 0 T) :
    ContinuousOn (fun p : ℝ × Directions n × Fin n => (W p.1).κ p.2.1 p.2.2)
      (Ico 0 T ×ˢ univ) := by
  let K := Ico 0 T ×ˢ (univ : Set (Directions n × Fin n))
  let D := fun p : ℝ × Directions n × Fin n => ((W p.1).κ p.2.1 p.2.2)⁻¹
  have hν : ContinuousOn (fun p : ℝ × Directions n × Fin n => (W p.1).ν p.2.1) K :=
    (continuous_normal h).comp (continuous_fst.prodMk continuous_snd.fst).continuousOn
      (fun p hp => ⟨hp.1,trivial⟩)
  suffices ContinuousOn D K by
    have hh := this.inv₀ (fun p hp => ((h _ hp.1).radii p.2.1).1 p.2.2 |>.ne')
    exact hh.congr (fun _ _ => (inv_inv _).symm)
  intro p hp
  have ht := h p.1 hp.1
  choose r hr _ using ht.density
  let R := fun u => r u ∘ Tuple.sort (r u)
  have hR (u) : PrincipalRadii (Embedding.support (W p.1).X) u (R u) :=
    (hr u).reorder (Tuple.sort _)
  have ho (u) : Monotone (R u) := Tuple.monotone_sort _
  have hcont := continuous_ordered_radii (smooth_slice ht) hR ho
  have hc : Continuous (fun a : Directions n × Fin n => R a.1 a.2.rev) :=
    continuous_prod_of_discrete_right.mpr fun i => (continuous_apply i.rev).comp hcont
  let B := fun q : ℝ × Directions n × Fin n => R ((W q.1).ν q.2.1) q.2.2.rev
  have hb : ContinuousOn B K := hc.comp_continuousOn (hν.prodMk continuous_snd.snd.continuousOn)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  have hnear := uniform_radius_change
    (g := fun r => extend (Embedding.support (W r).X)) he (ht.smooth_support)
  have hclose : ∀ᶠ q in 𝓝[K] p, dist (D q) (B q) ≤ ε / 4 := by
    filter_upwards [self_mem_nhdsWithin,
      continuous_fst.continuousWithinAt.tendsto.eventually hnear] with q hq hq'
    have hq₀ := h q.1 hq.1
    have hh := form_dist (smooth_slice hq₀) (smooth_slice ht)
      ((hq₀.radii q.2.1).reorder Fin.revPerm) (hR _)
      (ordered_inverse hq₀ q.2.1) (ho _) (fun v => (hq' _ v).le) q.2.2.rev
    simpa only [D, B, Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] using hh
  have hbase := hclose.self_of_nhdsWithin hp
  filter_upwards [hclose, Metric.tendsto_nhds.mp (hb p hp).tendsto _ he] with q hq hq'
  apply lt_of_le_of_lt (dist_triangle4 _ (B q) (B p) _)
  rw [dist_comm (B p)]
  linarith

end ChristoffelMinkowski.Continuation
