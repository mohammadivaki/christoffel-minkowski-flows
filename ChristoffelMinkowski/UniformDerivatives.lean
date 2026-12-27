module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Uniform derivative estimates under changes of coordinates

All derivatives are ambient derivatives at the indicated points. The
sets need not be open. In particular, we can estimate the derivatives
of an extension on the sphere and compose it with a map into the sphere.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.Continuation
variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set E} {t : Set F} {f : ι → E → F} {g : ι → F → G} {m : ℕ}

structure JetBound (s : Set E) (f : ι → E → F) (m : ℕ) : Prop where
  smooth : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x
  bound : ∀ j ≤ m, ∃ B : ℝ, ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B

namespace JetBound

theorem mono (hf : JetBound s f m) {p : ℕ} (h : p ≤ m) : JetBound s f p :=
  ⟨hf.smooth, fun j hj => hf.bound j (hj.trans h)⟩

theorem uniform (hf : JetBound s f m) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ j ≤ m, ∀ i, ∀ x ∈ s, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B := by
  choose D hD using fun j : Iic m => hf.bound j j.prop
  obtain ⟨B, hB, he⟩ := (finite_range D).bddAbove.exists_ge 1
  exact ⟨B, hB, fun j hj i x hx => (hD ⟨j, hj⟩ i x hx).trans (he _ (mem_range_self _))⟩

theorem fixed {w : E → F} {K : Set E} (hK : IsCompact K) (hs : s ⊆ K)
    (hw : ∀ x ∈ K, ContDiffAt ℝ ∞ w x) : JetBound s (fun _ : ι => w) m := by
  refine ⟨fun _ x hx => hw x (hs hx), fun j _ => ?_⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ j w) K :=
    fun x hx => ((hw x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact ⟨C, fun _ x hx => hC x (hs hx)⟩

theorem derivative (hf : JetBound s f (m+1)) :
    JetBound s (fun i => fderiv ℝ (f i)) m := by
  refine ⟨fun i x hx => (hf.smooth i x hx).fderiv_right (by simp), fun j hj => ?_⟩
  obtain ⟨B, hb⟩ := hf.bound (j+1) (Nat.succ_le_succ hj)
  exact ⟨B, fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb i x hx⟩

theorem add {v : ι → E → F} (hf : JetBound s f m) (hv : JetBound s v m) :
    JetBound s (fun i x => f i x + v i x) m := by
  refine ⟨fun i x hx => (hf.smooth i x hx).add (hv.smooth i x hx), fun j hj => ?_⟩
  obtain ⟨C, hc⟩ := hf.bound j hj
  obtain ⟨D, hd⟩ := hv.bound j hj
  refine ⟨C+D, fun i x hx => ?_⟩
  rw [fun_iteratedFDeriv_add_apply ((hf.smooth i x hx).of_le (by simp))
    ((hv.smooth i x hx).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hc i x hx) (hd i x hx))

theorem linear (hf : JetBound s f m) (L : F →L[ℝ] G) :
    JetBound s (fun i x => L (f i x)) m := by
  refine ⟨fun i x hx => L.contDiff.contDiffAt.comp x (hf.smooth i x hx), fun j hj => ?_⟩
  obtain ⟨C, hc⟩ := hf.bound j hj
  exact ⟨‖L‖ * C, fun i x hx =>
    (L.norm_iteratedFDeriv_comp_left (hf.smooth i x hx) (by simp)).trans
      (mul_le_mul_of_nonneg_left (hc i x hx) (norm_nonneg _))⟩

theorem pair {v : ι → E → G} (hf : JetBound s f m) (hv : JetBound s v m) :
    JetBound s (fun i x => (f i x, v i x)) m := by
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add] using (hf.linear (ContinuousLinearMap.inl ℝ F G)).add
      (hv.linear (ContinuousLinearMap.inr ℝ F G))

private theorem neighborhood {w : E → F} {x : E} (hw : ContDiffAt ℝ ∞ w x) (j : ℕ) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ ContDiffOn ℝ j w V := by
  have h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ j w y :=
    (hw.of_le (by simp)).eventually (by simp)
  obtain ⟨V, hV, ho, hx⟩ := _root_.mem_nhds_iff.mp h
  exact ⟨V, ho.mem_nhds hx, ho, fun y hy => (hV hy : ContDiffAt ℝ j w y).contDiffWithinAt⟩

theorem comp (hg : JetBound t g m) (hf : JetBound s f m) (hmap : ∀ i, MapsTo (f i) s t) :
    JetBound s (fun i => g i ∘ f i) m := by
  refine ⟨fun i x hx => (hg.smooth i _ (hmap i hx)).comp x (hf.smooth i x hx), fun j hj => ?_⟩
  obtain ⟨C, _, hc⟩ := hg.uniform
  obtain ⟨D, hd, he⟩ := hf.uniform
  refine ⟨j.factorial * C * D ^ j, fun i x hx => ?_⟩
  have hfx := hf.smooth i x hx
  obtain ⟨V, hV, ho, hv⟩ := neighborhood (hg.smooth i _ (hmap i hx)) j
  obtain ⟨A, hA, ha, hfa⟩ := neighborhood hfx j
  obtain ⟨S, hS, hs, hxs⟩ := _root_.mem_nhds_iff.mp (inter_mem hA (hfx.continuousAt hV))
  have hfs := hfa.mono (show S ⊆ A from fun _ hy => (hS hy).1)
  have hm : MapsTo (f i) S V := fun _ hy => (hS hy).2
  rw [← iteratedFDerivWithin_of_isOpen j hs hxs]
  apply norm_iteratedFDerivWithin_comp_le hv hfs le_rfl ho.uniqueDiffOn hs.uniqueDiffOn hm hxs
  · intro l hl
    rw [iteratedFDerivWithin_of_isOpen l ho (hm hxs)]
    exact hc l (hl.trans hj) i _ (hmap i hx)
  · intro l h₁ hl
    rw [iteratedFDerivWithin_of_isOpen l hs hxs]
    exact (he l (hl.trans hj) i x hx).trans (le_self_pow₀ hd (by omega))

theorem compact_comp {K : Set F} {w : F → G} (hf : JetBound s f m) (hK : IsCompact K)
    (hmap : ∀ i, MapsTo (f i) s K) (hw : ∀ x ∈ K, ContDiffAt ℝ ∞ w x) :
    JetBound s (fun i x => w (f i x)) m :=
  (fixed hK Subset.rfl hw).comp hf hmap

theorem smooth_comp [FiniteDimensional ℝ F] {w : F → G}
    (hf : JetBound s f m) (hw : ContDiff ℝ ∞ w) : JetBound s (fun i x => w (f i x)) m := by
  obtain ⟨B, hb⟩ := hf.bound 0 (Nat.zero_le _)
  refine hf.compact_comp (isCompact_closedBall 0 B) ?_ (fun _ _ => hw.contDiffAt)
  intro i x hx
  exact mem_closedBall_zero_iff.mpr (by simpa only [norm_iteratedFDeriv_zero] using hb i x hx)

theorem congr {v : ι → E → F} (hf : JetBound s f m) (hs : IsOpen s)
    (he : ∀ i, EqOn (v i) (f i) s) : JetBound s v m := by
  have hh (i : ι) (x : E) (hx : x ∈ s) : v i =ᶠ[𝓝 x] f i :=
    eventually_of_mem (hs.mem_nhds hx) fun _ hx' => he i hx'
  refine ⟨fun i x hx => (hf.smooth i x hx).congr_of_eventuallyEq (hh i x hx), fun j hj => ?_⟩
  obtain ⟨B, hb⟩ := hf.bound j hj
  exact ⟨B, fun i x hx => by rw [((hh i x hx).iteratedFDeriv ℝ j).eq_of_nhds]; exact hb i x hx⟩

end JetBound

/-- Differentiate N(q(x)) = p(x). A compact set of invertible first
derivatives of N suffices for bounds on every derivative of q. -/
theorem inverse_coordinates [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {N : ι → F → F} {q : ι → E → F} {p : E → F} {K : Set (F →L[ℝ] F)}
    (hs : IsOpen s) (hN : ∀ m, JetBound t N m)
    (hp : ∀ m, JetBound s (fun _ : ι => p) m)
    (hq : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (q i) x) (hmap : ∀ i, MapsTo (q i) s t)
    (hb : ∃ C : ℝ, ∀ y ∈ t, ‖y‖ ≤ C)
    (he : ∀ i, EqOn (N i ∘ q i) p s)
    (hK : IsCompact K) (hi : ∀ v ∈ K, v.IsInvertible)
    (hd : ∀ i, ∀ x ∈ s, fderiv ℝ (N i) (q i x) ∈ K) (m : ℕ) :
    JetBound s q m := by
  have hz : JetBound s q 0 := by
    obtain ⟨C, hc⟩ := hb
    refine ⟨hq, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact ⟨C, fun i x hx => by rw [norm_iteratedFDeriv_zero]; exact hc _ (hmap i hx)⟩
  induction m with
  | zero => exact hz
  | succ m ih =>
    have hdn := (hN (m+1)).derivative.comp ih hmap
    have hinv := hdn.compact_comp (w := ContinuousLinearMap.inverse) hK hd
      (fun v hv => (hi v hv).contDiffAt_map_inverse)
    have hdp := (hp (m+1)).derivative
    let B := ContinuousLinearMap.compL ℝ E F F
    have hcomp : ContDiff ℝ ∞ (fun r : (F →L[ℝ] F) × (E →L[ℝ] F) => B r.1 r.2) :=
      (B.contDiff.comp contDiff_fst).clm_apply contDiff_snd
    have hjet : JetBound s (fun i => fderiv ℝ (q i)) m := by
      apply ((hinv.pair hdp).smooth_comp hcomp).congr hs
      intro i x hx
      have hh : N i ∘ q i =ᶠ[𝓝 x] p := eventually_of_mem (hs.mem_nhds hx) fun _ hx' => he i hx'
      have h := hh.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (((hN 0).smooth i _ (hmap i hx)).differentiableAt (by simp))
        ((hq i x hx).differentiableAt (by simp))] at h
      ext v
      exact ((hi _ (hd i x hx)).inverse_apply_eq.mpr
        (congrArg (fun L : E →L[ℝ] F => L v) h.symm)).symm
    refine ⟨hq, fun j hj => ?_⟩
    cases j with
    | zero => exact hz.bound 0 le_rfl
    | succ j =>
      obtain ⟨C, hc⟩ := hjet.bound j (Nat.le_of_succ_le_succ hj)
      exact ⟨C, fun i x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hc i x hx⟩

end ChristoffelMinkowski.Continuation
