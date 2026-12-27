module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.SpatialJets
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Joint regularity of all spatial derivatives

For the temporal regularity argument the joint differentiability order
is fixed, while the spatial order is arbitrary. We start with the
uniform topology in time. The chain rule also allows a fixed smooth
change of the space variables, in particular radial projection.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped ContDiff

namespace ChristoffelMinkowski.LabelFlow

variable {E F G D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {T : ℝ} {U : Set E} {m : ℕ∞} {f : ℝ → E → F} {g : ℝ → E → G}

/-- Joint regularity through order `m` of each spatial derivative. -/
structure Mixed (m : ℕ∞) (T : ℝ) (U : Set E) (f : ℝ → E → F) : Prop where
  domain : IsOpen U
  slices : ∀ t ∈ Icc 0 T, ContDiffOn ℝ ∞ (f t) U
  jets : ∀ q : ℕ, ContDiffOn ℝ m
    (fun p : ℝ × E => iteratedFDeriv ℝ q (f p.1) p.2) (Icc 0 T ×ˢ U)

namespace Mixed

theorem joint (h : Mixed m T U f) :
    ContDiffOn ℝ m f.uncurry (Icc 0 T ×ˢ U) :=
  (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    |>.comp_contDiffOn (h.jets 0)

theorem derivative (h : Mixed m T U f) :
    Mixed m T U (fun t => fderiv ℝ (f t)) :=
  ⟨h.domain, fun t ht => (h.slices t ht).fderiv_of_isOpen h.domain (by simp),
    TauCeti.contDiffOn_spatial_jets_fderiv m f h.jets⟩

theorem pair (h : Mixed m T U f) (hg : Mixed m T U g) :
    Mixed m T U (fun t x => (f t x, g t x)) :=
  ⟨h.domain, fun t ht => (h.slices t ht).prodMk (hg.slices t ht),
    TauCeti.contDiffOn_spatial_jets_prodMk h.domain m f g h.slices hg.slices h.jets hg.jets⟩

theorem comp {W : Set F} {Φ : F → G} (h : Mixed m T U f)
    (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) (hmap : ∀ t ∈ Icc 0 T, MapsTo (f t) U W) :
    Mixed m T U (fun t x => Φ (f t x)) :=
  ⟨h.domain, fun t ht => hΦ.comp (h.slices t ht) (hmap t ht),
    TauCeti.contDiffOn_spatial_jets_comp h.domain hW m f Φ h.slices hΦ hmap h.jets⟩

theorem smooth_comp {Φ : F → G} (h : Mixed m T U f) (hΦ : ContDiff ℝ ∞ Φ) :
    Mixed m T U (fun t x => Φ (f t x)) :=
  h.comp isOpen_univ hΦ.contDiffOn (fun _ _ => mapsTo_univ _ _)

theorem add {g : ℝ → E → F} (h : Mixed m T U f) (hg : Mixed m T U g) :
    Mixed m T U (fun t x => f t x + g t x) :=
  (h.pair hg).smooth_comp (contDiff_fst.add contDiff_snd)

theorem sub {g : ℝ → E → F} (h : Mixed m T U f) (hg : Mixed m T U g) :
    Mixed m T U (fun t x => f t x - g t x) :=
  (h.pair hg).smooth_comp (contDiff_fst.sub contDiff_snd)

theorem mul {f g : ℝ → E → ℝ} (h : Mixed m T U f) (hg : Mixed m T U g) :
    Mixed m T U (fun t x => f t x * g t x) :=
  (h.pair hg).smooth_comp (contDiff_fst.mul contDiff_snd)

theorem fixed {Φ : E → F} (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) :
    Mixed m T U (fun _ => Φ) := by
  refine ⟨hU, fun _ _ => hΦ, ?_⟩
  intro q
  have hh : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ q Φ) U :=
    fun x hx => ((hΦ.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
      (by simp)).contDiffWithinAt
  exact (hh.of_le (WithTop.coe_le_coe.mpr le_top)).comp contDiffOn_snd (fun _ hp => hp.2)

theorem time {Φ : ℝ → F} (hU : IsOpen U) (hΦ : ContDiffOn ℝ m Φ (Icc 0 T)) :
    Mixed m T U (fun t _ => Φ t) := by
  refine ⟨hU, fun _ _ => contDiffOn_const, ?_⟩
  rintro (_|q)
  · exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.contDiff.comp_contDiffOn (hΦ.comp contDiffOn_fst (fun _ hp => hp.1))
  · simp only [iteratedFDeriv_succ_const, Pi.zero_apply]
    exact contDiffOn_const

theorem apply_jet {q : ℕ} {a : D → E [×q]→L[ℝ] F} {b : D → Fin q → E}
    {S : Set D} (ha : ContDiffOn ℝ m a S)
    (hb : ∀ i, ContDiffOn ℝ m (fun x => b x i) S) :
    ContDiffOn ℝ m (fun x => a x (b x)) S := by
  induction q with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
    apply (L.contDiff.comp_contDiffOn ha).congr
    intro x _
    change a x (b x) = a x _
    exact congrArg (a x) (Subsingleton.elim _ _)
  | succ q ih =>
    let L : (E [×q + 1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] E [×q]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) F)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    have hL : ContDiff ℝ m L :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [×q + 1]→L[ℝ] F)
        (F := E →L[ℝ] E [×q]→L[ℝ] F) L
    have hh := ih (a := fun x => L (a x) (b x 0)) (b := fun x i => b x i.succ)
      ((hL.comp_contDiffOn ha).clm_apply (hb 0)) (fun i => hb i.succ)
    apply hh.congr
    intro x _
    change a x (b x) = a x (Fin.cons (b x 0) (fun i => b x i.succ))
    exact congrArg (a x) (by ext i; cases i using Fin.cases <;> simp)

theorem of_apply_jet [FiniteDimensional ℝ E] {q : ℕ} {a : D → E [×q]→L[ℝ] F}
    {S : Set D} (ha : ∀ v, ContDiffOn ℝ m (fun x => a x v) S) :
    ContDiffOn ℝ m a S := by
  induction q with
  | zero =>
    let L := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv
    exact L.comp_contDiffOn_iff.mp (ha 0)
  | succ q ih =>
    let L : (E [×q + 1]→L[ℝ] F) ≃L[ℝ] (E →L[ℝ] E [×q]→L[ℝ] F) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (q + 1) => E) F)
      |>.toContinuousLinearEquiv
    have hL : ContDiff ℝ m L.symm :=
      ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (F := E [×q + 1]→L[ℝ] F)
        (E := E →L[ℝ] E [×q]→L[ℝ] F) L.symm
    have hc : ContDiffOn ℝ m (fun x => L (a x)) S :=
      contDiffOn_clm_apply.mpr fun v => ih (fun w => ha (Fin.cons v w))
    exact (hL.comp_contDiffOn hc).congr fun x _ => (L.symm_apply_apply _).symm

/-- Joint regularity persists under a fixed smooth change of spatial variables. -/
theorem precomp [FiniteDimensional ℝ D] {S : Set D} {u : D → E}
    (h : Mixed m T U f) (hS : IsOpen S) (hu : ContDiffOn ℝ ∞ u S) (hm : MapsTo u S U) :
    Mixed m T S (fun t x => f t (u x)) := by
  refine ⟨hS, fun t ht => (h.slices t ht).comp hu hm, ?_⟩
  intro q
  have hd := fixed (m := m) (T := T) hS hu
  have hp := contDiffOn_fst.prodMk hd.joint
  have hj (r : ℕ) := (h.jets r).comp hp (fun _ hx => ⟨hx.1, hm hx.2⟩)
  apply of_apply_jet
  intro v
  let A (c : OrderedFinpartition q) (p : ℝ × D) :=
    (ftaylorSeries ℝ (f p.1) (u p.2)).compAlongOrderedFinpartition
      (ftaylorSeries ℝ u p.2) c v
  have ha (c : OrderedFinpartition q) : ContDiffOn ℝ m (A c) (Icc 0 T ×ˢ S) :=
    apply_jet (b := fun (p : ℝ × D) i => iteratedFDeriv ℝ (c.partSize i) u p.2 (v ∘ c.emb i))
      (hj c.length) (fun i => apply_jet (b := fun _ : ℝ × D => v ∘ c.emb i) (hd.jets _)
        (fun _ => contDiffOn_const))
  apply (ContDiffOn.sum (s := Finset.univ) (fun i _ => ha i)).congr
  intro p h₀
  change iteratedFDeriv ℝ q (f p.1 ∘ u) p.2 v = _
  rw [iteratedFDeriv_comp ((h.slices _ h₀.1).contDiffAt (h.domain.mem_nhds (hm h₀.2)))
    (hu.contDiffAt (hS.mem_nhds h₀.2)) (by simp)]
  simp only [FormalMultilinearSeries.taylorComp,sum_apply]

/-- Smoothness as a map to continuous paths implies joint continuity of
all spatial derivatives. -/
theorem of_continuousMap [FiniteDimensional ℝ E] {G : E → C(Icc (0:ℝ) T,F)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U)
    (he : ∀ t : Icc (0:ℝ) T, ∀ x, G x t = f t x) :
    Mixed 0 T U f := by
  let ev := fun t : Icc (0:ℝ) T => (ContinuousMap.evalCLM ℝ t : C(Icc (0:ℝ) T,F) →L[ℝ] F)
  have he' (t : Icc (0:ℝ) T) : f t = ev t ∘ G := (funext (he t)).symm
  refine ⟨hU, ?_, ?_⟩
  · intro t ht
    rw [he' ⟨t,ht⟩]
    exact (ev ⟨t,ht⟩).contDiff.comp_contDiffOn hG
  intro q
  apply of_apply_jet
  intro v
  have hc : ContinuousOn (fun p : ℝ × E => iteratedFDeriv ℝ q G p.2 v) (Icc 0 T ×ˢ U) :=
    (apply_jet (b := fun _ => v) ((fixed (m := 0) (T := T) hU hG).jets q)
      (fun _ => contDiffOn_const)).continuousOn
  rw [WithTop.coe_zero,contDiffOn_zero]
  apply continuousOn_iff_continuous_domRestrict.mpr
  have ht : Continuous (fun p : Icc (0:ℝ) T ×ˢ U => (⟨p.val.1,p.prop.1⟩ : Icc (0:ℝ) T)) :=
    (continuous_subtypeVal.fst).subtype_mk _
  apply ((continuousOn_iff_continuous_domRestrict.mp hc).eval ht).congr
  intro p
  let t : Icc (0:ℝ) T := ⟨p.val.1,p.prop.1⟩
  change _ = iteratedFDeriv ℝ q (f t) p.val.2 v
  rw [he' t,(ev t).iteratedFDeriv_comp_left (hG.contDiffAt (hU.mem_nhds p.prop.2)) (by simp)]
  rfl

end Mixed

end ChristoffelMinkowski.LabelFlow
