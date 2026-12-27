module

public import ChristoffelMinkowski.LabelFlowGeometry
public import ChristoffelMinkowski.SmoothLabels
public import ChristoffelMinkowski.MotionExtension
public import ChristoffelMinkowski.SupportRegularity

/-!
# Changes of labels

At time zero the labels are the outward normals of the prescribed initial
embedding. We use its immersion and the local inverse of the Gauss
parametrization to check the differential of this change of labels.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.LabelFlow
open Spherical Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {Z : Slice n} {T t : ℝ} {z : Ambient n}
  {s : ℝ → Ambient n → ℝ}

variable {B : WeakLimit.Support (Ambient n) n} {X : C(Directions n, Ambient n)}
  {ν : Directions n → Directions n} {f : Ambient n → Ambient n}

/-- An ambient extension of a smooth bijection of the sphere with injective
tangent differential. -/
structure Labels (f : Ambient n → Ambient n) (ν : Directions n → Directions n) : Prop where
  value : ∀ y : Directions n, f y.val = (ν y).val
  bijective : Function.Bijective ν
  smooth : ∀ y : Directions n, ContDiffAt ℝ ∞ f y.val
  injective : ∀ y : Directions n, InjOn (fderiv ℝ f y.val) (Tangent y : Set (Ambient n))

theorem Labels.tangent (h : Labels f ν) (y : Directions n) (v : Ambient n)
    (hv : v ∈ Tangent y) : fderiv ℝ f y.val v ∈ Tangent (ν y) := by
  obtain ⟨c,hc,hd⟩ := InitialSphere.tangent y v
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv)
  have he := ((h.smooth (c 0)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun r => (c r).val) 0 hd
  rw [hc] at he
  have hn := he.norm_sq
  simp only [Function.comp_apply, hc, h.value, norm_eq_of_mem_sphere, one_pow] at hn
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  exact (mul_eq_zero.mp (hn.unique (hasDerivAt_const _ _))).resolve_left two_ne_zero

theorem Labels.comp {g : Ambient n → Ambient n} {η : Directions n → Directions n}
    (h : Labels f ν) (h' : Labels g η) : Labels (g ∘ f) (η ∘ ν) where
  value y := by rw [Function.comp_apply, h.value, h'.value]; rfl
  bijective := h'.bijective.comp h.bijective
  smooth y := (show ContDiffAt ℝ ∞ g (f y.val) by rw [h.value]; exact h'.smooth _).comp _
    (h.smooth y)
  injective y := by
    have hg : DifferentiableAt ℝ g (f y.val) := by
      rw [h.value]
      exact (h'.smooth _).differentiableAt (by simp)
    rw [fderiv_comp _ hg ((h.smooth y).differentiableAt (by simp)), h.value]
    intro v hv w hw he
    exact h.injective y hv hw
      (h'.injective (ν y) (h.tangent y _ hv) (h.tangent y _ hw) he)

theorem Labels.immersion (h : Labels f ν) (hB : B.Strict)
    (he : ∀ y, X y = z + B.embedding (ν y)) : Immersed X := by
  let g := fun u => z + B.gauss u
  refine ⟨g ∘ f, fun y => ?_⟩
  have hg : ContDiffAt ℝ ∞ g (f y.val) := by
    rw [h.value]
    exact contDiffAt_const.add (B.gauss_smooth _)
  refine ⟨by rw [Function.comp_apply, h.value, he]; rfl, hg.comp _ (h.smooth y), ?_⟩
  rw [fderiv_comp _ (hg.differentiableAt (by simp))
    ((h.smooth y).differentiableAt (by simp)), h.value]
  have hD : fderiv ℝ g (ν y).val = fderiv ℝ B.gauss (ν y).val :=
    (((B.gauss_smooth _).differentiableAt (by simp)).hasFDerivAt.const_add z).fderiv
  rw [hD]
  intro v hv w hw hwv
  let a : Tangent (ν y) := ⟨_,h.tangent y v hv⟩
  let b : Tangent (ν y) := ⟨_,h.tangent y w hw⟩
  have heq : B.dGauss (ν y) a = B.dGauss (ν y) b := Subtype.ext hwv
  exact h.injective y hv hw (congrArg Subtype.val ((B.dGauss_bijective hB _).1 heq))

theorem initial_bijective (ho : Embedding.Outward Z.X Z.ν) (hi : Function.Injective Z.X)
    (he : ∀ y, Z.X y - z = B.embedding (Z.ν y)) : Function.Bijective Z.ν := by
  have : Nonempty (Directions n) := directions_nonempty _
  constructor
  · intro y w h
    apply hi
    exact sub_left_inj.mp ((he y).trans ((congrArg B.embedding h).trans (he w).symm))
  · intro u
    obtain ⟨y,hy⟩ := (Embedding.support_max Z.X u).1
    exact ⟨y,ho.unique u y (fun w => ((Embedding.support_max Z.X u).2
      (mem_range_self w)).trans_eq hy.symm)⟩

theorem initial_smooth (hB : B.Strict) (hs : Immersed Z.X)
    (he : ∀ y, Z.X y - z = B.embedding (Z.ν y)) (y : Directions n) :
    ContDiffAt ℝ ∞ (fun w => (Z.ν (directionOf w)).val) y.val := by
  have hn : Continuous Z.ν := by
    apply (B.embedding_closed hB).isEmbedding.continuous_iff.mpr
    rw [show B.embedding ∘ Z.ν = fun y => Z.X y - z from (funext he).symm]
    exact Z.X.continuous.sub continuous_const
  obtain ⟨A,hA⟩ := hs
  obtain ⟨g,hg,hge⟩ := immersed_inverse (gauss_immersed hB) (B.embedding_outward hB) (Z.ν y)
  let F := fun w => A (unit w) - z
  have h₀ : unit y.val = y.val := by simp [unit]
  have hF : ContDiffAt ℝ ∞ F y.val := by
    have hc : ContDiffAt ℝ ∞ A (unit y.val) := h₀.symm ▸ (hA y).2.1
    exact (hc.comp y.val (unit_smooth (tube_ne (tube_sphere _ y.prop)))).sub contDiffAt_const
  have he₀ : F y.val = B.embedding (Z.ν y) := by
    unfold F
    rw [h₀, (hA y).1, he]
  rw [← he₀] at hg
  apply (hg.comp y.val hF).congr_of_eventuallyEq
  have hc : Tendsto (Z.ν ∘ directionOf) (𝓝 y.val) (𝓝 (Z.ν y)) := by
    have hd : Tendsto directionOf (𝓝 y.val) (𝓝 y) := by
      simpa only [direction_unit] using (directionOf_cont (tube_sphere _ y.prop)).tendsto
    exact (hn.tendsto y).comp hd
  filter_upwards [hc.eventually hge, (tube_open _).mem_nhds (tube_sphere _ y.prop)] with w hw hw'
  rw [Function.comp_apply, show F w = B.embedding (Z.ν (directionOf w)) by
    unfold F; rw [← directionOf_val hw', (hA _).1, he]]
  exact hw.symm

theorem ScalarSolution.initial_labels (h : ScalarSolution k φ Z T z s) (hT : 0 < T)
    (ho : Embedding.Outward Z.X Z.ν) (hi : Function.Injective Z.X) (hs : Immersed Z.X) :
    Labels (fun w => (Z.ν (directionOf w)).val) Z.ν := by
  obtain ⟨B,h₀,hB⟩ := h.model (t := 0) ⟨le_rfl,hT⟩
  have he := initial_gauss h hB h₀ ho
  let f := fun w => (Z.ν (directionOf w)).val
  have hf (y : Directions n) : f y.val = (Z.ν y).val := by simp [f,direction_unit]
  have hc : ∀ y : Directions n, ContDiffAt ℝ ∞ f y.val := initial_smooth hB hs he
  refine ⟨hf,initial_bijective ho hi he,hc,?_⟩
  intro y
  let g := fun x => z + B.gauss x
  have hg : ContDiffAt ℝ ∞ g (f y.val) := by
    rw [hf]
    exact contDiffAt_const.add (B.gauss_smooth _)
  have heq (u : Directions n) : (g ∘ f) u.val = Z.X u := by
    rw [Function.comp_apply,hf]
    change z + B.embedding (Z.ν u) = _
    rw [← he, add_sub_cancel]
  have hinj := tangent_immersion hs heq y (hg.comp y.val (hc y))
  rw [fderiv_comp _ (hg.differentiableAt (by simp)) ((hc y).differentiableAt (by simp))] at hinj
  intro v hv w hw he'
  exact hinj hv hw (congrArg (fderiv ℝ g (f y.val)) he')

end ChristoffelMinkowski.LabelFlow
