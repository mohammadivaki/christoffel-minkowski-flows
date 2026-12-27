module

public import ChristoffelMinkowski.ShortRotation

/-!
# Smooth dependence of the initial fields on rotations

To differentiate an orbit in Hölder norm, we extend a smooth field
homogeneously near the sphere and compose it with a linear function of
the rotation parameter.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime Continuation

variable {α : ℝ≥0} {T c C : ℝ} {n k : ℕ} {s f φ : Ambient n → ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : Ambient n} {Q : Ambient n → Rotation n}

def composeField : (E →L[ℝ] F) →L[ℝ] Field n α T E →L[ℝ] Field n α T F :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).compHolder₂.comp HolderSpace.constL

theorem composeField_apply (L : E →L[ℝ] F) (z : Field n α T E) (p) :
    composeField L z p = L (z p) := by
  rw [composeField,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compHolder₂_apply,
    HolderSpace.constL_apply,HolderSpace.const_apply,ContinuousLinearMap.id_apply]

theorem extend_field {a : Ambient n → E} (h : ∀ u : Directions n, ContDiffAt ℝ ∞ a u.val) :
    ∃ G : Ambient n → E, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∀ u : Directions n, G u.val = a u.val := by
  have hc : IsCompact (sphere (0 : Ambient n) 1) := isCompact_sphere _ _
  have ho : IsOpen ({0}ᶜ : Set (Ambient n)) := isClosed_singleton.isOpen_compl
  have hs : sphere (0 : Ambient n) 1 ⊆ ({0}ᶜ : Set (Ambient n)) := by
    intro y hy
    show y ≠ 0
    exact norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere ⟨y,hy⟩]; norm_num)
  have he : ContDiffOn ℝ ∞ (a ∘ unit) ({0}ᶜ : Set (Ambient n)) := fun y hy =>
    ((h ⟨_,unit_mem hy⟩).comp y (unit_smooth hy)).contDiffWithinAt
  obtain ⟨G,hG,hg,h'⟩ := extend_smooth _ hc ho hs he
  refine ⟨G,hG,hg,fun u => (h' u.val u.property).self_of_nhds.trans ?_⟩
  simp [unit]

theorem static_orbit {a : Ambient n → State n} {V : States n α T}
    (hα : 0 < α) (hα₁ : α ≤ 1) (ha : ∀ u : Directions n, ContDiffAt ℝ ∞ a u.val)
    (hV : ∀ p, V p = a p.val.space.val) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) V) x := by
  obtain ⟨_,_,hi⟩ := static_smooth hα hα₁ (f := id (α := Ambient n)) (fun _ => contDiffAt_id)
  obtain ⟨X,hX,_⟩ := hi T
  obtain ⟨G,hG,hg,h'⟩ := extend_field ha
  obtain ⟨_,_,hp⟩ := post_exists hG hg zero_le_one
  obtain ⟨P,hP⟩ := hp α (Cyl (Directions n) T) inferInstance
  let L := composeField (n := n) (α := α) (T := T) (E := Ambient n) (F := Ambient n)
  let A := composeField (n := n) (α := α) (T := T) (E := State n) (F := State n)
  have hl := (L.contDiff.contDiffAt.comp x h.direct).clm_apply (contDiffAt_const (c := X))
  have hb := (A.contDiff.contDiffAt.comp x h.conjugate_smooth).clm_apply
    (hP.smooth.contDiffAt.comp x hl)
  apply hb.congr_of_eventuallyEq
  refine Eventually.of_forall fun y => ?_
  ext1 p
  simp only [Function.comp_apply,A,L,composeField_apply,hP.value,hX,id_eq,
    rotate_apply,hV,rotateSlab,space_slabMk]
  exact congrArg (conjugate (Q y)) (h' (rotatePoint (Q y) p.val.space)).symm


variable {D : Problem α k φ s f T c C}

theorem Problem.orbit (D : Problem α k φ s f T c C) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) D.Z) x :=
  static_orbit D.exponent D.exponent_lt.le (state_smooth D.data.smooth.sphere) D.trace.value h

theorem Evolution.term_orbit (U : Evolution D) (h : SmoothRotations Q x) :
    ContDiffAt ℝ ∞ (fun y => rotate (Q y) (D.b U.Y)) x := by
  have ha := D.exponent
  have hb := D.exponent_lt.le
  have hf := variation_smooth D.data.localBounds.sphere
  have hg := variation_smooth (prescribed_smooth D.datum)
  obtain ⟨_,_,hF⟩ := static_smooth ha hb hf
  obtain ⟨_,_,hG⟩ := static_smooth ha hb hg
  obtain ⟨F,hF',_⟩ := hF T
  obtain ⟨G,hG',_⟩ := hG T
  obtain ⟨V,hV,_⟩ := time_field n ha hb D.time D.time_le
  let I := liftPrimitive n α T (mu k φ D.time U.Y)
  have he (y) : rotate (Q y) (D.b U.Y) =
      product V (rotate (Q y) F) + product I (rotate (Q y) G) := by
    ext1 p
    rw [HolderSpace.add_apply,product_apply,product_apply,hV,
      rotate_apply,rotate_apply,rotate_apply,D.term.value _ U.mem,hF',hG',
      map_add,map_smul,map_smul]
    have ht : (rotateSlab (Q y) p).val.time = p.val.time := by
      rw [rotateSlab,time_slabMk,coe_slabTime]
    rw [ht,show I p = _ from D.term.lift _ U.mem p]
  simp_rw [he]
  exact ((product V).contDiff.contDiffAt.comp x (static_orbit ha hb hf hF' h)).add
    ((product I).contDiff.contDiffAt.comp x (static_orbit ha hb hg hG' h))

end ChristoffelMinkowski.Short

