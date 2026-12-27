module

public import ChristoffelMinkowski.EndpointConvexEstimates
public import ChristoffelMinkowski.LabelUniqueness

/-!
# Separation of the original labels up to a finite endpoint

At either end of a chord, the interior tangent ball bounds the
normal component of the chord by its squared length divided by 2ρ.
The inward speed is at most U by Lemma 5.2. Differentiating the
squared chord length and integrating the resulting inequality rules
out collapse of distinct labels and of tangent vectors.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {T t m U B ρ : ℝ} {P : Continuation.Bounds} {Y : C(Directions n, Ambient n)}

namespace FiniteEstimates

variable (h : FiniteEstimates k φ P m U B W T)
include h

theorem velocity_chord (hd : WeakLimit.StrictData (area n) k φ)
    (hm : 0 < m) (hU : 0 < U) (hw : SolvesOn k φ W 0 T)
    (hρ : 0 < ρ) (ht : t ∈ Ico 0 T)
    (hr : ∀ u, ∃ r, PrincipalRadii (Embedding.support (W t).X) u r ∧ ∀ i, ρ ≤ r i)
    (hwidth : ∀ u, 2 * ρ ≤ Embedding.support (W t).X u + Embedding.support (W t).X (-u))
    (y z : Directions n) :
    -U * ‖(W t).X y - (W t).X z‖ ^ 2 ≤ 2 * ρ * ⟪(W t).X y - (W t).X z,(W t).D y⟫ := by
  have : Nonempty (Directions n) := ⟨y⟩
  have hs (x v) : ⟪(W t).X x,v.val⟫ ≤ Embedding.support (W t).X v :=
    (Embedding.support_max (W t).X v).2 (mem_range_self x)
  have hc (x) := (Embedding.contact_value ((hw t ht).outward.supporting x)).symm
  obtain ⟨hpos,hch⟩ := Label.normal_chord hρ hr (hwidth _) (hs y) (hc y) (hs z) (hc z)
  have hμ := hm.trans_le (h.global_term t ht).1
  have ha := mul_pos hμ (Real.rpow_pos_of_pos (hd.positive ((W t).ν y)) (-(1:ℝ)/k))
  rw [(hw t ht).motion,velocity,real_inner_smul_right,mul_left_comm]
  refine (mul_le_mul_of_nonpos_left hch (neg_nonpos.mpr hU.le)).trans
    (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hpos))
  change -U ≤ _ - speedF k W t y
  linarith only [ha,(h.upper t ht y).1]

theorem chord_bound (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hm : 0 < m) (hU : 0 < U) (hw : SolvesOn k φ W 0 T) :
    ∃ M > 0, ∀ t ∈ Ico 0 T, ∀ y z,
      ‖(W 0).X y - (W 0).X z‖ ^ 2 ≤ Real.exp (M*t) * ‖(W t).X y - (W t).X z‖ ^ 2 := by
  obtain ⟨ρ,hρ,hr⟩ := h.interior_radii hkn hU hw
  let M := 2*U/ρ
  refine ⟨M,by unfold M; positivity,?_⟩
  intro t ht y z
  let Z := fun r => (W r).X y - (W r).X z
  let D := fun r => (W r).D y - (W r).D z
  let f := fun r => ⟪Z r,Z r⟫
  let d := fun r => 2 * ⟪Z r,D r⟫
  have hi : Icc (0:ℝ) t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hd' (r) (h' : r ∈ Icc (0:ℝ) t) : HasDerivAt f (d r) r := by
    have hh := (hw r (hi h')).regular.derivative.self_of_nhds
    have hz : HasDerivAt Z (D r) r := (hh y).sub (hh z)
    exact (hz.inner ℝ hz).congr_deriv (by rw [real_inner_comm (Z r) (D r),← two_mul])
  have hg (r) (h' : r ∈ Icc (0:ℝ) t) : 0 ≤ M * f r + d r := by
    have hw' := hi h'
    have h₁ := h.velocity_chord hd hm hU hw hρ hw' (hr r hw').1 (hr r hw').2 y z
    have h₂ := h.velocity_chord hd hm hU hw hρ hw' (hr r hw').1 (hr r hw').2 z y
    rw [← neg_sub ((W r).X y) ((W r).X z),inner_neg_left,norm_neg] at h₂
    rw [show f r = ‖Z r‖ ^ 2 from real_inner_self_eq_norm_sq (Z r)]
    simp only [M,d,Z,D,inner_sub_right]
    field_simp
    linarith only [h₁,h₂]
  let F := fun r => Real.exp (M*r) * f r
  let F' := fun r => Real.exp (M*r) * (M * f r + d r)
  have hF (r) (h' : r ∈ Icc (0:ℝ) t) : HasDerivAt F (F' r) r := by
    apply ((((hasDerivAt_id' r).const_mul M).exp).mul (hd' r h')).congr_deriv
    unfold F'
    ring
  have hmono : MonotoneOn F (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := F') (convex_Icc 0 t)
      (fun r hr => (hF r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hF r (interior_subset hr)).hasDerivWithinAt)
      (fun r hr => mul_nonneg (Real.exp_pos _).le (hg r (interior_subset hr)))
  simpa only [F,f,Z,real_inner_self_eq_norm_sq,mul_zero,Real.exp_zero,one_mul] using
    hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1

theorem limit_chord_bound (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hT : 0 < T) (hm : 0 < m) (hU : 0 < U) (hw : SolvesOn k φ W 0 T)
    (hy : ∀ y, Tendsto (fun t => (W t).X y) (𝓝[<] T) (𝓝 (Y y))) :
    ∃ C > 0, ∀ y z, ‖(W 0).X y - (W 0).X z‖ ^ 2 ≤ C * ‖Y y - Y z‖ ^ 2 := by
  obtain ⟨M,_,hb⟩ := h.chord_bound hkn hd hm hU hw
  refine ⟨Real.exp (M*T),Real.exp_pos _,fun y z => ?_⟩
  have hi : Tendsto (fun t => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have he := (hi.const_mul M).rexp
  apply ge_of_tendsto (he.mul (((hy y).sub (hy z)).norm.pow 2))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)] with t ht ht'
  exact hb t ⟨le_of_lt ht',ht⟩ y z

end FiniteEstimates
end ChristoffelMinkowski.Spherical
