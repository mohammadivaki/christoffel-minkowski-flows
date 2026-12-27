module

public import ChristoffelMinkowski.PaperMotion

/-!
# Oriented critical points of the height function

Fix a point inside the initial body. Among the two unit normals to
the tangent plane, choose the one pointing away from this point.
At the initial time this is the supporting normal. The orientation
condition is closed, including when a tangent plane passes through
the chosen point.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper.ConvexOpen
open Spherical Continuation Homotopy

variable {n : ℕ} {X : Motion n}

/-- An ambient extension near the parameter sphere. -/
structure Chart (X : Motion n) where
  Z : ℝ → Ambient n → Ambient n
  value : ∀ (t : Time) (y : Directions n), Z t.val y.val = X t y
  smooth : ∀ (t : Time) (y : Directions n), ContDiffAt ℝ ∞ Z.uncurry (t.val,y.val)

theorem tangent_dimension (y : Directions n) : Module.finrank ℝ (Tangent y) = n := by
  let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨by simp [Ambient]⟩
  exact Submodule.finrank_orthogonal_span_singleton (n := n) (norm_ne_zero_iff.mp (by simp))

namespace Chart

variable (D : Chart X) {t : Time} {y u : Directions n} {c : Ambient n}

def differential (t : Time) (y : Directions n) : Ambient n →L[ℝ] Ambient n :=
  fderiv ℝ (D.Z t.val) y.val

theorem slice (t : Time) (y : Directions n) : ContDiffAt ℝ ∞ (D.Z t.val) y.val :=
  (D.smooth t y).comp (f := fun z => (t.val,z)) _ (contDiffAt_const.prodMk contDiffAt_id)

include D in
theorem continuous_map : Continuous (fun p : Time × Directions n => X p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,z⟩
  simp only [← D.value]
  exact (D.smooth s z).continuousAt.comp_of_eq
    (f := fun p : Time × Directions n => (p.1.val,p.2.val)) (by fun_prop) rfl

theorem continuous_differential :
    Continuous (fun p : Time × Directions n => D.differential p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,z⟩
  exact (Newton.smooth_spatial_fderiv (D.smooth s z)).continuousAt.comp_of_eq
    (f := fun p : Time × Directions n => (p.1.val,p.2.val)) (by fun_prop) rfl

include D in
theorem eventually_immersion (hi : Immersed (X t)) :
    ∀ᶠ s in 𝓝 t, Immersed (X s) := by
  have he : ∀ᶠ s in 𝓝 t, ∀ p ∈ (univ : Set (Directions n × Directions n)),
      ⟪p.1.val,p.2.val⟫ = 0 → D.differential s p.1 p.2.val ≠ 0 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨y,v⟩ _
    by_cases h : ⟪y.val,v.val⟫ = 0
    · have hne : D.differential t y v.val ≠ 0 := by
        intro he
        have hv : v.val = 0 := tangent_immersion hi (D.value t) y (D.slice t y)
          (tangentVector y v h).prop (Submodule.zero_mem _) (by rw [map_zero]; exact he)
        exact (norm_ne_zero_iff.mp (by simp : ‖v.val‖ ≠ 0)) hv
      have hh : Continuous (fun p : Time × Directions n × Directions n =>
          D.differential p.1 p.2.1 p.2.2.val) :=
        (D.continuous_differential.comp (continuous_fst.prodMk continuous_snd.fst)).clm_apply
          (by fun_prop)
      exact (hh.continuousAt.eventually_ne hne).mono fun _ hz _ => hz
    · have hh : Continuous (fun p : Time × Directions n × Directions n =>
          ⟪p.2.1.val,p.2.2.val⟫) := by fun_prop
      exact (hh.continuousAt.eventually_ne h).mono fun _ hz h' => (hz h').elim
  filter_upwards [he] with s hs
  refine ⟨D.Z s.val,fun y => ⟨D.value s y,D.slice s y,?_⟩⟩
  intro v hv w hw heq
  by_contra hne
  have h : v - w ≠ 0 := sub_ne_zero.mpr hne
  let z : Directions n := ⟨‖v - w‖⁻¹ • (v - w),by simp [norm_smul,h]⟩
  have hz : z.val ∈ Tangent y := (Tangent y).smul_mem _ ((Tangent y).sub_mem hv hw)
  apply hs (y,z) trivial (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz)
  change fderiv ℝ (D.Z s.val) y.val (‖v - w‖⁻¹ • (v - w)) = 0
  rw [map_smul,map_sub,heq,sub_self,smul_zero]

def Critical (t : Time) (y u : Directions n) : Prop :=
  ∀ w : Ambient n, ⟪y.val,w⟫ = 0 → ⟪D.differential t y w,u.val⟫ = 0

def Oriented (c : Ambient n) (t : Time) (y u : Directions n) : Prop :=
  D.Critical t y u ∧ 0 ≤ ⟪X t y - c,u.val⟫

theorem critical_of_contact (h : Embedding.Contact (X t) u y) : D.Critical t y u := by
  intro w hw
  obtain ⟨q,hq,hd⟩ := InitialSphere.tangent y w hw
  have hm : IsLocalMax (fun r => ⟪D.Z t.val (q r).val,u.val⟫) 0 :=
    Eventually.of_forall fun r => by simpa only [D.value,hq] using h (q r)
  have he : HasFDerivAt (D.Z t.val) (D.differential t y) (q 0).val := by
    rw [hq]
    exact ((D.slice t y).differentiableAt (by simp)).hasFDerivAt
  have hv := (he.comp_hasDerivAt (f := fun r => (q r).val) 0 hd).inner ℝ
    (hasDerivAt_const _ u.val)
  simpa using hm.hasDerivAt_eq_zero hv

theorem exists_oriented (c : Ambient n) (t : Time) (y : Directions n) :
    ∃ u, D.Oriented c t y u := by
  let A := (D.differential t y).toLinearMap.comp (Tangent y).subtype
  have hne : (LinearMap.range A)ᗮ ≠ ⊥ := by
    intro he
    have hh := LinearMap.finrank_range_le A
    rw [Submodule.orthogonal_eq_bot_iff.mp he,finrank_top,tangent_dimension] at hh
    simp [Ambient] at hh
  obtain ⟨w,hw,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let u : Directions n := ⟨‖w‖⁻¹ • w,by simp [norm_smul,hn]⟩
  have hc : D.Critical t y u := by
    intro v hv
    have ha : D.differential t y v ∈ LinearMap.range A :=
      ⟨⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv⟩,rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp ((LinearMap.range A)ᗮ.smul_mem _ hw) _ ha
  rcases le_total 0 ⟪X t y - c,u.val⟫ with h|h
  · exact ⟨u,hc,h⟩
  · refine ⟨-u,fun v hv => ?_,?_⟩
    · rw [coe_neg_sphere,inner_neg_right,hc v hv,neg_zero]
    · rw [coe_neg_sphere,inner_neg_right]
      exact neg_nonneg.mpr h

theorem oriented_closed (c : Ambient n) : IsClosed {p : Time × Directions n × Directions n |
    D.Oriented c p.1 p.2.1 p.2.2} := by
  have hL : Continuous (fun p : Time × Directions n × Directions n =>
      D.differential p.1 p.2.1) :=
    D.continuous_differential.comp (continuous_fst.prodMk continuous_snd.fst)
  have hX : Continuous (fun p : Time × Directions n × Directions n => X p.1 p.2.1) :=
    D.continuous_map.comp (continuous_fst.prodMk continuous_snd.fst)
  let A := fun (w : Ambient n) (p : Time × Directions n × Directions n) =>
    w - ⟪p.2.1.val,w⟫ • p.2.1.val
  have he : {p : Time × Directions n × Directions n | D.Critical p.1 p.2.1 p.2.2} =
      ⋂ w, {p : Time × Directions n × Directions n |
        ⟪D.differential p.1 p.2.1 (A w p),p.2.2.val⟫ = 0} := by
    ext p
    rw [mem_ofPred,mem_iInter]
    constructor
    · intro h w
      exact h (A w p) (by simp [A,inner_sub_right,real_inner_smul_right])
    · intro h w hw
      simpa only [A,mem_ofPred_eq,hw,zero_smul,sub_zero] using h w
  refine IsClosed.inter (s₁ := {p : Time × Directions n × Directions n |
    D.Critical p.1 p.2.1 p.2.2}) (s₂ := {p | 0 ≤ ⟪X p.1 p.2.1 - c,p.2.2.val⟫}) ?_ ?_
  · rw [he]
    exact isClosed_iInter fun w => isClosed_eq
      ((hL.clm_apply (show Continuous (A w) by unfold A; fun_prop)).inner (𝕜 := ℝ) (by fun_prop))
      continuous_const
  · exact isClosed_le continuous_const ((hX.sub continuous_const).inner (𝕜 := ℝ) (by fun_prop))

theorem contact_of_oriented (ht : InitialHypersurface (X t))
    (hpos : ∀ y u, Embedding.Contact (X t) u y → 0 < ⟪X t y - c,u.val⟫)
    (h : D.Oriented c t y u) : Embedding.Contact (X t) u y := by
  obtain ⟨v,hv⟩ := ht.supporting y
  have hc := D.critical_of_contact hv
  let L := D.differential t y
  have hL (w : Tangent y) : L w.val ∈ Tangent v := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [real_inner_comm]
    exact hc _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.prop)
  let A : Tangent y →ₗ[ℝ] Tangent v :=
    (L.toLinearMap.comp (Tangent y).subtype).codRestrict (Tangent v) hL
  have hs : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((tangent_dimension y).trans (tangent_dimension v).symm)).mp
    have hi := tangent_immersion ht.immersion (D.value t) y (D.slice t y)
    exact fun a b he => Subtype.ext (hi a.prop b.prop (congrArg Subtype.val he))
  let a := ⟪v.val,u.val⟫
  let w := u.val - a • v.val
  have hw : ⟪v.val,w⟫ = 0 := by simp [w,a,inner_sub_right,real_inner_smul_right]
  obtain ⟨z,hz⟩ := hs ⟨w,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw⟩
  have he : D.differential t y z.val = w := congrArg Subtype.val hz
  have hw' : ⟪w,u.val⟫ = 0 := he ▸ h.1 _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.prop)
  have heq : u.val = a • v.val := by
    apply sub_eq_zero.mp
    change w = 0
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    conv_lhs => rhs; change u.val - a • v.val
    rw [inner_sub_right,real_inner_smul_right,hw',real_inner_comm v.val w,hw,mul_zero,sub_zero]
  have ha : 0 ≤ a := by
    have hh := h.2
    rw [heq,real_inner_smul_right] at hh
    exact nonneg_of_mul_nonneg_left hh (hpos y v hv)
  intro z
  rw [heq,real_inner_smul_right,real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hv z) ha

end Chart

end ChristoffelMinkowski.Paper.ConvexOpen
