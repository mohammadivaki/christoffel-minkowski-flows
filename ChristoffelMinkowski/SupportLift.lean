module

public import ChristoffelMinkowski.FiniteSupports

/-!
# Support functions on overlapping intervals

Injectivity of the support map identifies the paths on overlaps. We keep
the extension through time zero from the first interval. The uniqueness
of the supporting normal implies continuity of the normal in space and
time. Differentiability of the support function along great circles
identifies the image of the embedding with the whole boundary.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation Homotopy

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k} {T t : ℝ}

theorem support_path_of_finite (hf : ∀ T : ℝ, 0 < T → Nonempty (FiniteSupports A W T)) :
    Nonempty (SupportPath A W) := by
  let L (t : ℝ) := max 1 (t + 1)
  have hL (t : ℝ) : t < L t := (lt_add_one _).trans_le (le_max_right _ _)
  let F (t : ℝ) := Classical.choice (hf (L t) (zero_lt_one.trans_le (le_max_left _ _)))
  let x (t : ℝ) := if t < 0 then (F 0).x t else (F t).x t
  have he (t : ℝ) (ht : 0 ≤ t) : x t = (F t).x t := ite_eq_right ht.not_gt
  have hs (t : ℝ) (ht : 0 ≤ t) : A.S (x t) = Embedding.support (W t).X := by
    rw [he t ht, (F t).represented t ⟨ht, hL t⟩]
  refine ⟨x, fun t ht => ?_, hs, fun t ht => ?_⟩
  · apply ((F t).path t ⟨ht, hL t⟩).congr_of_eventuallyEq
    have hu : ∀ᶠ r in 𝓝 t, r < 0 → t = 0 := by
      rcases ht.eq_or_lt with heq | hp
      · exact Eventually.of_forall fun _ _ => heq.symm
      filter_upwards [lt_mem_nhds hp] with r hr hneg
      exact (lt_asymm hr hneg).elim
    filter_upwards [hu, gt_mem_nhds (hL t)] with r hr hr'
    by_cases hn : r < 0
    · rw [show x r = (F 0).x r from ite_eq_left hn, hr hn]
    exact A.injective ((hs r (le_of_not_gt hn)).trans
      ((F t).represented r ⟨le_of_not_gt hn, hr'⟩).symm)
  · rw [he t ht]
    exact (F t).inside t ⟨ht, hL t⟩

/-- A limit of outward normals is a supporting normal at the limiting
point. The tangent curves in the definition of Outward ensure uniqueness. -/
theorem continuous_normal (hw : SolvesOn k φ W 0 T) :
    ContinuousOn (fun p : ℝ × Directions n => (W p.1).ν p.2) (Ico 0 T ×ˢ univ) := by
  have : Nonempty (Directions n) := directions_nonempty _
  intro p hp
  apply tendsto_of_subseq_tendsto
  intro r hr
  obtain ⟨u, σ, hσ, hu⟩ := CompactSpace.tendsto_subseq (fun i => (W (r i).1).ν (r i).2)
  have h := (hw p.1 hp.1)
  have ht := tendsto_nhdsWithin_iff.mp (hr.comp hσ.tendsto_atTop)
  have hν := (continuous_subtypeVal.tendsto u).comp hu
  have hX := ((h.regular.position p.2).tendsto.comp ht.1).inner (𝕜 := ℝ) hν
  have hc : Embedding.Contact (W p.1).X u p.2 := by
    intro z
    have hz := ((h.regular.position z).tendsto.comp
      ((ht.1.fst_nhds).prodMk_nhds (tendsto_const_nhds (x := z)))).inner (𝕜 := ℝ) hν
    refine le_of_tendsto_of_tendsto hz hX ?_
    filter_upwards [ht.2] with j hj
    exact (hw _ hj.1).outward.supporting _ z
  rw [← h.outward.unique u p.2 hc] at hu
  exact ⟨σ, hu⟩

theorem continuous_normals (hw : SolvesOn k φ W 0 T) :
    ContinuousOn (fun p : ℝ × Directions n => ((W p.1).ν p.2).val) (Ico 0 T ×ˢ univ) :=
  continuous_subtypeVal.comp_continuousOn (continuous_normal hw)

namespace FiniteSupports

variable (F : FiniteSupports A W T)

theorem continuous_path : ContinuousOn F.x (Ico 0 T) :=
  fun t ht => (F.path t ht).continuousAt.continuousWithinAt

include F in
theorem continuous_support :
    ContinuousOn (fun p : ℝ × Directions n => Embedding.support (W p.1).X p.2)
      (Ico 0 T ×ˢ univ) := by
  have hs : ContinuousOn (fun p : ℝ × Directions n => A.S (F.x p.1)) (Ico 0 T ×ˢ univ) :=
    A.S.continuous.comp_continuousOn
      (F.continuous_path.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  refine (hs.eval continuous_snd.continuousOn).congr ?_
  intro p hp
  exact DFunLike.congr_fun (F.represented p.1 hp.1).symm p.2

include F in
theorem continuous_speed (hkn : k ≤ n) (hw : SolvesOn k φ W 0 T) :
    ContinuousOn (fun p : ℝ × Directions n => speedF k W p.1 p.2) (Ico 0 T ×ˢ univ) := by
  have hc : ContinuousOn (fun p : ℝ × Directions n => A.P (F.x p.1)) (Ico 0 T ×ˢ univ) :=
    A.continuous.comp_continuousOn
      (F.continuous_path.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  have hd : ContinuousOn (fun p : ℝ × Directions n => (W p.1).p ((W p.1).ν p.2))
      (Ico 0 T ×ˢ univ) := by
    refine (hc.eval (continuous_normal hw)).congr ?_
    intro p hp
    dsimp only
    rw [F.density hp.1 (hw _ hp.1)]
  have hp (p : ℝ × Directions n) (h : p ∈ Ico 0 T ×ˢ univ) :
      0 < (W p.1).p ((W p.1).ν p.2) := by
    obtain ⟨r, hr, he⟩ := (hw _ h.1).density ((W p.1).ν p.2)
    exact (pk_pos hkn hr.1).trans_eq he
  refine (hd.rpow_const (p := -(1 : ℝ) / k) (fun p h => Or.inl (hp p h).ne')).congr ?_
  intro p h
  have hs := hw _ h.1
  dsimp only
  rw [speedF, curvatureSpeed_eq hkn (fun i => inv_pos.mp ((hs.radii p.2).1 i)),
    Embedding.density_at_normal hs.density (hs.radii p.2)]

end FiniteSupports

/-- Two points in the same supporting plane have the same tangential
components by differentiation along great circles. -/
theorem eq_of_supporting_plane {s p : Directions n → ℝ} (h : Prescribed k s p)
    {x z : Ambient n} (hx : x ∈ Approximation.body s) (hz : z ∈ Approximation.body s)
    (u : Directions n) (he : ⟪x, u.val⟫ = s u) (hf : ⟪z, u.val⟫ = s u) : x = z := by
  by_contra hn
  let d := x - z
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let v : Directions n := ⟨‖d‖⁻¹ • d, by simp [norm_smul, hd.ne']⟩
  have ho : ⟪u.val, v.val⟫ = 0 := by
    rw [real_inner_comm]
    change ⟪‖d‖⁻¹ • d, u.val⟫ = 0
    rw [real_inner_smul_left, show d = x - z from rfl, inner_sub_left, he, hf, sub_self, mul_zero]
  let c := circle u v ho
  have h₀ : c 0 = u := Subtype.ext (by simp [c, circle])
  have hc : HasDerivAt (fun t => (c t).val) v.val 0 := by
    simpa [c, circle] using!
      (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
  obtain ⟨r, hr, _⟩ := h u
  obtain ⟨_, hR⟩ := hr.2
  obtain ⟨a, ha, _⟩ := hR v ho
  have heq (y : Ambient n) (hy : y ∈ Approximation.body s) (he' : ⟪y, u.val⟫ = s u) :
      a 0 = ⟪y, v.val⟫ := by
    have hm : IsLocalMin (fun t => s (c t) - ⟪y, (c t).val⟫) 0 := by
      apply Eventually.of_forall
      intro t
      change s (c 0) - ⟪y, (c 0).val⟫ ≤ _
      rw [h₀, he', sub_self]
      exact sub_nonneg.mpr (hy _)
    simpa [sub_eq_zero] using hm.hasDerivAt_eq_zero
      (ha.self_of_nhds.sub ((hasDerivAt_const _ y).inner ℝ hc))
  have hv : ⟪d, v.val⟫ = 0 := by
    rw [show d = x - z from rfl, inner_sub_left, ← heq x hx he, ← heq z hz hf, sub_self]
  change ⟪d, ‖d‖⁻¹ • d⟫ = 0 at hv
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hd.ne'] at hv
  exact hd.ne' hv

/-- Each boundary point lies in a supporting plane. The support function
of the embedding has only one point of contact in that plane. -/
theorem range_eq_frontier (h : SolvesAt k φ W t) :
    range (W t).X = frontier (Continuation.body (W t)) := by
  have : Nonempty (Directions n) := directions_nonempty _
  let s := Embedding.support (W t).X
  have hm (y) : (W t).X y ∈ Approximation.body s := fun u =>
    (Embedding.support_max (W t).X u).2 (mem_range_self y)
  change range (W t).X = frontier (Approximation.body s)
  apply Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    refine ⟨subset_closure (hm y), fun hi => ?_⟩
    have hg := (Approximation.mem_interior_iff s.continuous).mp hi ((W t).ν y)
    exact (sub_pos.mp hg).ne (Embedding.contact_value (h.outward.supporting y)).symm
  · intro x hx
    have hz : x ∈ Approximation.body s :=
      (Approximation.compact_body s.continuous).isClosed.closure_eq ▸ hx.1
    have hn := mt (Approximation.mem_interior_iff s.continuous (z := x)).mpr hx.2
    push Not at hn
    obtain ⟨u, hu⟩ := hn
    have he : ⟪x, u.val⟫ = s u := le_antisymm (hz u) (sub_nonpos.mp hu)
    obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X u).1
    exact ⟨y, eq_of_supporting_plane h.density (hm y) hz u hy he⟩

end ChristoffelMinkowski.Spherical
