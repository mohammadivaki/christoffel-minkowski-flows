module

public import ChristoffelMinkowski.LabelFlowMotion
public import TauCeti.Analysis.Sobolev.Trace.Reflection.Seeley
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Extension across the initial time

We apply Seeley's extension in the time variable. A fixed time cutoff
localizes the reflected terms to the original interval. The extension
is smooth near each initial direction to every finite order. It agrees
with the original support function at all nonnegative times.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

/-- The support function equation in Gauss coordinates. -/
structure ClosedSolution (k : ℕ) (φ : Ambient n → ℝ) (Z : Slice n) (T : ℝ)
    (z : Ambient n) (s : ℝ → Ambient n → ℝ) : Prop where
  initial : ∀ u : Directions n, s 0 u.val = Embedding.support Z.X u - ⟪z,u.val⟫
  smooth : ∀ t ∈ Ico 0 T, ∀ u : Directions n, ContDiffWithinAt ℝ ∞ s.uncurry
    (Icc 0 T ×ˢ univ) (t,u.val)
  positive : ∀ t ∈ Ico 0 T, ∀ u : Directions n, 0 < s t u.val
  strict : ∀ t ∈ Ico 0 T, ∀ u v : Directions n, ⟪u.val,v.val⟫ = 0 →
    0 < Newton.form (s t) u.val v.val v.val
  equation : ∀ t ∈ Ico 0 T, ∀ u : Directions n, HasDerivWithinAt (fun r => s r u.val)
    (multiplier (area n) k (Newton.density k (s t)) (fun v => φ v.val) *
      φ u.val ^ (-(1:ℝ) / k) - Newton.density k (s t) u ^ (-(1:ℝ) / k)) (Icc 0 T) t

/-- Uniform short-time existence for the scalar equation in the class of initial
data used in the continuation argument of Proposition 6.3. -/
def ClosedShortTime (k : ℕ) (φ : Ambient n → ℝ) : Prop :=
  ∀ δ D : ℝ, 0 < δ → 0 < D → ∀ K : Set (Fin n → ℝ), IsCompact K →
    (∀ v ∈ K, ∀ i, 0 < v i) → ∀ B : ℕ → ℝ, ∃ T > 0, ∀ Z : Slice n,
      Initial k Z δ D K B → ∃ z s, ClosedSolution k φ Z T z s

section Extension
open TauCeti.HalfSpaceExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ × E → ℝ} {x : E} {χ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
/-- At each finite order the regularity of f along the time interval
persists for all nearby spatial points. -/
theorem tube_regular (h : ∀ t ∈ Ico 0 T,
    ContDiffWithinAt ℝ ∞ f (Icc 0 T ×ˢ univ) (t,x)) (m : ℕ)
    (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ Iio T) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ tsupport χ ∩ Ici 0,
      ContDiffWithinAt ℝ m f (upperHalfSpace E) (t,y) := by
  suffices hh : ∀ᶠ y in 𝓝 x, ∀ t ∈ tsupport χ ∩ Ici 0, t ∈ tsupport χ ∩ Ici 0 →
      ContDiffWithinAt ℝ m f (upperHalfSpace E) (t,y) from
    hh.mono fun _ hy t ht => hy t ht ht
  apply (hc.isCompact.inter_right isClosed_Ici).eventually_forall_of_forall_eventually
  intro t hτ
  have H := (contDiffWithinAt_infty.mp (h t ⟨hτ.2,ht hτ.1⟩) m).eventually (by simp)
  have he := (continuous_swap.tendsto (x,t)).eventually (eventually_nhdsWithin_iff.mp H)
  filter_upwards [he] with q hq hq'
  have hu : q.2 < T := ht hq'.1
  have hp : q.swap ∈ Icc 0 T ×ˢ (univ : Set E) := ⟨⟨hq'.2,hu.le⟩,mem_univ _⟩
  apply (hq (mem_insert_of_mem _ hp)).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Prod.fst ⁻¹' Iio T, continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hu),
    fun _ hy => ⟨⟨mem_upperHalfSpace.mp hy.2, le_of_lt hy.1⟩,mem_univ _⟩⟩

theorem smooth_reflection (h : ∀ t ∈ Ico 0 T,
    ContDiffWithinAt ℝ ∞ f (Icc 0 T ×ˢ univ) (t,x))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (ht : tsupport χ ⊆ Iio T) :
    ContDiffAt ℝ ∞ (seeleyExtension (fun q => χ q.1 * f q)) (0,x) := by
  apply contDiffAt_infty.mpr
  intro m
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp (tube_regular h m hc ht)
  obtain ⟨ψ,hψ,_,h₁,_,hs⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    ho (singleton_subset_iff.mpr hx)
  let g := fun q : ℝ × E => ψ q.2 * (χ q.1 * f q)
  have hg : ContDiffOn ℝ m g (upperHalfSpace E) := by
    intro q hq
    by_cases h₁ : q.2 ∈ tsupport ψ
    · by_cases h₂ : q.1 ∈ tsupport χ
      · have hf := hU (hs h₁) q.1 ⟨h₂,mem_upperHalfSpace.mp hq⟩
        exact ((hψ.comp contDiff_snd).of_le (by simp)).contDiffWithinAt.mul
          (((hχ.comp contDiff_fst).of_le (by simp)).contDiffWithinAt.mul hf)
      · apply ContDiffAt.contDiffWithinAt
        apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [(continuous_fst.tendsto q).eventually
          (notMem_tsupport_iff_eventuallyEq.mp h₂)] with p hp
        change χ p.1 = 0 at hp
        simp [g,hp]
    · apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [(continuous_snd.tendsto q).eventually
        (notMem_tsupport_iff_eventuallyEq.mp h₁)] with p hp
      change ψ p.2 = 0 at hp
      simp [g,hp]
  have hs : ContDiff ℝ m (seeleyExtension g) := by
    have hg' : ContDiffOn ℝ (m : ℕ∞) g (upperHalfSpace E) := by simpa using hg
    simpa using contDiff_seeleyExtension hg'
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto ((0:ℝ),x)).eventually
    (h₁ x (mem_singleton x))] with p hp
  change ψ p.2 = 1 at hp
  rcases le_or_gt 0 p.1 with h | h
  · simp only [seeleyExtension_of_nonneg _ h,g,hp,one_mul]
  · simp only [seeleyExtension_of_neg _ h,g,timeScale_apply,hp,one_mul]

theorem ClosedSolution.extend (h : ClosedSolution k φ Z T z s) (hT : 0 < T) :
    ∃ S, ScalarSolution k φ Z T z S ∧ ∀ t, 0 ≤ t → S t = s t := by
  obtain ⟨χ,hχ,_,h₁,hc,hsub⟩ := isCompact_singleton.exists_contDiff_cutoff_eventuallyEq_one
    isOpen_Iio (singleton_subset_iff.mpr (show (0:ℝ) ∈ Iio T from hT))
  let F := fun p : ℝ × Ambient n => χ p.1 * s.uncurry p
  let S := fun t x => if 0 ≤ t then s t x else seeleyExtension F (t,x)
  have he (r : ℝ) (hr : 0 ≤ r) : S r = s r := by simp [S,hr]
  have hs (r : ℝ) (hr : r ∈ Ico 0 T) (u : Directions n) :
      ContDiffAt ℝ ∞ S.uncurry (r,u.val) := by
    rcases hr.1.eq_or_lt with h₀ | h₀
    · subst r
      apply (smooth_reflection (fun t ht => h.smooth t ht u) hχ hc hsub).congr_of_eventuallyEq
      filter_upwards [(continuous_fst.tendsto ((0:ℝ),u.val)).eventually
        (h₁ 0 (mem_singleton _))] with p hp
      change χ p.1 = 1 at hp
      change S p.1 p.2 = seeleyExtension F p
      by_cases h₀ : 0 ≤ p.1
      · rw [he p.1 h₀,seeleyExtension_of_nonneg F h₀]
        simp [F,hp,Function.uncurry]
      · simp only [S,ite_eq_right h₀]
    · have hU : Icc 0 T ×ˢ (univ : Set (Ambient n)) ∈ 𝓝 (r,u.val) :=
        prod_mem_nhds (Icc_mem_nhds h₀ hr.2) univ_mem
      apply ((h.smooth r hr u).contDiffAt hU).congr_of_eventuallyEq
      filter_upwards [hU] with p hp
      exact congrFun (he p.1 hp.1.1) p.2
  refine ⟨S,⟨?_,hs,?_,?_,?_⟩,he⟩
  · rw [he 0 le_rfl]
    exact h.initial
  · intro r hr
    rw [he r hr.1]
    exact h.positive r hr
  · intro r hr
    rw [he r hr.1]
    exact h.strict r hr
  · intro r hr u
    rw [he r hr.1]
    have hd := Space.has_dt ((hs r hr u).differentiableAt (by simp))
    have hg := (h.equation r hr u).congr (f₁ := fun t => S t u.val)
      (fun t ht => congrFun (he t ht.1) _) (congrFun (he r hr.1) _)
    have hu := uniqueDiffOn_Icc hT r ⟨hr.1,hr.2.le⟩
    exact hd.congr_deriv ((hd.hasDerivWithinAt.derivWithin hu).symm.trans (hg.derivWithin hu))

end Extension

theorem of_closed (hkn : k ≤ n) (h : ClosedShortTime k φ) : ShortTime k φ := by
  apply of_scalar hkn
  intro δ D hδ hD K hK hpos B
  obtain ⟨T,hT,hs⟩ := h δ D hδ hD K hK hpos B
  refine ⟨T,hT,?_⟩
  intro Z hZ
  obtain ⟨z,s,he⟩ := hs Z hZ
  obtain ⟨S,hS,_⟩ := he.extend hT
  exact ⟨z,S,hS⟩

end ChristoffelMinkowski.LabelFlow
