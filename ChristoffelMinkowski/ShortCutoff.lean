module

public import ChristoffelMinkowski.ShortRegion
public import ChristoffelMinkowski.ShortPost
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A common neighborhood of the initial data

We localize the speed where the density stays positive. The resulting
map is smooth on the whole Hölder space, and it gives the original
equation on a ball of uniform radius about each initial field.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T c C d M L R : ℝ} {n k : ℕ} {s f : Ambient n → ℝ}
    {Z : States n α T}

theorem extend_smooth {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : E → Y)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hF : ContDiffOn ℝ ∞ F U) :
    ∃ G : E → Y, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ ∀ x ∈ K, G =ᶠ[𝓝 x] F := by
  obtain ⟨ψ,hψ,_,he,hc,hs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  refine ⟨fun x => ψ x • F x,hF.contDiff_smul_of_tsupport_subset hU hψ.contDiffOn hs,
    hc.smul_right,fun x hx => ?_⟩
  filter_upwards [he x hx] with y hy
  rw [hy,one_smul]

theorem speed_cutoff (n k : ℕ) (hd : 0 < d) (M : ℝ) :
    ∃ G : State n → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      ∀ z ∈ region n k d M, G =ᶠ[𝓝 z] localSpeed k := by
  let U := {z : State n | 0 < polynomial k z}
  have ho : IsOpen U := isOpen_lt continuous_const (polynomial_smooth _).continuous
  exact extend_smooth _ (region_compact _ _ _ _) ho (fun _ hz => hd.trans_le hz.2)
    (fun _ hz => (localSpeed_smooth hz).contDiffWithinAt)

def Tube (n k : ℕ) (d M R : ℝ) : Prop :=
  ∀ z ∈ region n k d M, closedBall z R ⊆ region n k (d/2) (M+1)

theorem tube_exists (n k : ℕ) (hd : 0 < d) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧ Tube n k d M R := by
  let U := {z : State n | ‖z‖ < M + 1 ∧ d / 2 < polynomial k z}
  have ho : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (polynomial_smooth _).continuous)
  have he : region n k d M ⊆ U := fun _ hz =>
    ⟨hz.1.trans_lt (lt_add_one _),(half_lt_self hd).trans_le hz.2⟩
  obtain ⟨R,hR,hr⟩ := (region_compact _ _ _ _).exists_cthickening_subset_open ho he
  refine ⟨R,hR,fun z hz y hy => ?_⟩
  obtain ⟨ha,hb⟩ := hr (mem_cthickening_of_dist_le y z R _ hz hy)
  exact ⟨ha.le,hb.le⟩

theorem Trace.near (h : Trace s M Z) (hs : Data k c C s f) (hc : 0 ≤ c)
    (ht : Tube n k (floorDensity n k c) M R) {Y : States n α T}
    (hy : Y ∈ closedBall Z R) (p) :
    Y p ∈ region n k (floorDensity n k c / 2) (M+1) := by
  apply ht (Z p)
  · exact ⟨(Z.norm_apply_le _).trans h.bound,by rw [h.value]; exact hs.floor hc _⟩
  rw [mem_closedBall,dist_eq_norm,← HolderSpace.sub_apply]
  rw [mem_closedBall,dist_eq_norm] at hy
  exact ((Y-Z).norm_apply_le _).trans hy

theorem support_close {s g : Ambient n → ℝ} {x : Directions n} (hs : c ≤ s x.val)
    (he : ∀ v : Directions n, ⟪x.val,v.val⟫ = 0 → c ≤ form s x.val v.val v.val)
    (hd : ‖state g x.val - state s x.val‖ < c) :
    0 < g x.val ∧ ∀ v : Directions n, ⟪x.val,v.val⟫ = 0 → 0 < form g x.val v.val v.val := by
  rw [Prod.norm_def,Prod.snd_sub,Prod.norm_def,max_lt_iff,max_lt_iff] at hd
  refine ⟨?_,fun v hv => ?_⟩
  · have hh : ‖g x.val - s x.val‖ < c := hd.2.1
    rw [Real.norm_eq_abs,abs_lt] at hh
    linarith [hh.1]
  · let Q := (state g x.val).2.2 - (state s x.val).2.2
    have hh : ‖Q‖ < c := hd.2.2
    have hi := (abs_real_inner_le_norm v.val (Q v.val)).trans
      (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _))
    rw [norm_eq_of_mem_sphere,one_mul,mul_one] at hi
    have hl := (abs_lt.mp (hi.trans_lt hh)).1
    unfold Q at hl
    rw [sub_apply,inner_sub_right,state_form _ _ _ _ hv hv,state_form _ _ _ _ hv hv] at hl
    linarith [he v hv]


abbrev Nonlinear (n : ℕ) (α : ℝ≥0) (T : ℝ) := States n α T → Round n α T

structure LocalModel (k : ℕ) (d M : ℝ) (P : Nonlinear n α T) : Prop where
  value : ∀ (u : States n α T) p, u p ∈ region n k d M → P u p = localSpeed k (u p)
  rate : ∀ (z u : States n α T) p, z p ∈ region n k d M →
    fderiv ℝ P z u p = fderiv ℝ (localSpeed k) (z p) (u p)

theorem local_model (n k : ℕ) (hd : 0 < d) (hM : 0 ≤ M) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (T : ℝ), ∃ P : Nonlinear n α T,
      LocalModel k d (M+1) P ∧ ∀ Z : States n α T, ‖Z‖ ≤ M →
      ∀ {K : ℝ} (W : Response n α T), ‖W‖ ≤ K → Contraction.Frozen P Z W K L := by
  obtain ⟨G,hs,hc,he⟩ := speed_cutoff n k hd (M+1)
  obtain ⟨B,hB,h⟩ := post_exists hs hc hM
  refine ⟨B,hB,fun α T => ?_⟩
  obtain ⟨P,hP⟩ := h α (Cyl (Directions n) T) inferInstance
  refine ⟨P,⟨?_,?_⟩,fun _ hz _ _ hw => hP.frozen hw hz⟩
  · intro u p hp
    exact (hP.value _ _).trans (he _ hp).self_of_nhds
  · intro z u p hp
    rw [hP.rate,(he _ hp).fderiv_eq]

theorem Tube.mono (ht : Tube n k d M R) {r : ℝ} (hr : r ≤ R) : Tube n k d M r :=
  fun _ hz => (closedBall_subset_closedBall hr).trans (ht _ hz)

theorem Trace.state_value (h : Trace s M Z) (hs : Data k c C s f) (hc : 0 ≤ c)
    (ht : Tube n k (floorDensity n k c) M R) (hR : 0 ≤ R)
    {P : Nonlinear n α T} (hp : LocalModel k (floorDensity n k c / 2) (M+1) P)
    (p) : P Z p = f p.val.space.val := by
  rw [hp.value Z p (h.near hs hc ht (mem_closedBall_self hR) p),h.value,hs.speed]

theorem Trace.angular (h : Trace s M Z) (hs : Data k c C s f) (hc : 0 ≤ c)
    (ht : Tube n k (floorDensity n k c) M R) (hR : 0 ≤ R)
    {P : Nonlinear n α T} (hp : LocalModel k (floorDensity n k c / 2) (M+1) P)
    {A : Directions n → Array n} (ha : Linearized k s A) (u : States n α T)
    (x : Directions n) t {g : Ambient n → ℝ} (hg : ContDiffAt ℝ 2 g x.val)
    (he : u (slabMk x t) = variation g x.val) :
    fderiv ℝ P Z u (slabMk x t) = angular (A x) g x.val := by
  rw [hp.rate _ _ _ (h.near hs hc ht (mem_closedBall_self hR) _),h.value,space_slabMk,he]
  exact (ha.rate x g hg).symm

end ChristoffelMinkowski.Short

