module

public import ChristoffelMinkowski.PaperArea
public import ChristoffelMinkowski.PaperMonotonicity

/-!
# Conservation of Wₙ₋ₖ and the scale of the limit

We use Lemma 4.1 on each finite interval. The identity between
the conserved integral and the Steiner coefficient also identifies
the scale in (6.6) without reference to a parametrization.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Paper

open Spherical Continuation Homotopy

open ConvexBody Introduction

variable {n k : ℕ} {Y L : C(Directions n, Ambient n)}
  {X : Motion n} {φ : Directions n → ℝ} {γ : ℝ}

theorem Flow.integral_constant (h : Flow k φ X) (hk : 0 < k) (hkn : k ≤ n)
    (hf : Positive φ) (t : Time) :
    pairing (area n) (Embedding.support (X t)) (density k (X t)) =
      pairing (area n) (Embedding.support (X (time 0))) (density k (X (time 0))) := by
  obtain ⟨W,rfl,hw⟩ := h.lift hkn
  let f := fun r => pairing (area n) (Embedding.support (W r).X) (W r).p
  have hp : Positive (fun u : Directions n => radial φ u.val) := by
    simpa only [radial_val] using hf
  have hd (r) (hr : r ∈ Ico 0 (t.val+1)) :
      HasDerivWithinAt f 0 (Ico 0 (t.val+1)) r :=
    (Spherical.lemma_4_1_of_positive hk hkn hp
      (W := W) (fun u hu => hw u hu.1) hr).1
  have ht : t.val ∈ Ico 0 (t.val+1) := ⟨t.prop,lt_add_of_pos_right _ one_pos⟩
  have h₀ : (0:ℝ) ∈ Ico 0 (t.val+1) := ⟨le_rfl,ht.1.trans_lt ht.2⟩
  have he := (convex_Ico 0 (t.val+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => 0) (C := 0) hd (fun _ _ => le_of_eq norm_zero) h₀ ht
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at he
  have h₁ := hw _ ht.1
  have h₂ := hw _ h₀.1
  rw [initial_motion,motion,density_eq h₁.injective h₁.smooth h₁.density,
    density_eq h₂.injective h₂.smooth h₂.density]
  exact he

theorem Flow.quermass_constant (h : Flow k φ X) (hk : 0 < k) (hkn : k ≤ n)
    (hf : Positive φ) (t : Time) :
    quermassintegralMixed (n-k) (bodyOf (h.convex t)) =
      quermassintegralMixed (n-k) (bodyOf (h.convex (time 0))) := by
  have he := h.integral_constant hk hkn hf t
  rw [pairing,pairing,quermass_identity hkn (h.convex t),
    quermass_identity hkn (h.convex (time 0))] at he
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  exact mul_left_cancel₀ (by positivity) he

/-- In particular, k = n is the volume preserving flow. -/
theorem Flow.volume_constant (h : Flow n φ X) (hn : 0 < n) (hf : Positive φ) (t : Time) :
    volume.real (enclosed (X t)) = volume.real (enclosed (X (time 0))) := by
  have he := h.quermass_constant hn le_rfl hf t
  rw [Nat.sub_self,quermass_zero,quermass_zero] at he
  exact he

theorem factor_6_6 (hkn : k ≤ n) (hy : InitialHypersurface Y) (hl : InitialHypersurface L)
    (hp : Prescribed k (Embedding.support L) (fun u => γ * φ u)) :
    γ * (∫ u, Embedding.support L u * φ u ∂area n) =
      (∫ u, Embedding.support Y u * density k Y u ∂area n) ↔
      quermassintegralMixed (n-k) (bodyOf hl) = quermassintegralMixed (n-k) (bodyOf hy) := by
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have he := quermass_identity hkn hl
  rw [density_eq hl.strictInitial.injective hl.strictInitial.immersion hp] at he
  simp_rw [mul_left_comm _ γ, integral_const_mul] at he
  rw [he,quermass_identity hkn hy,mul_right_inj' (by positivity)]

end ChristoffelMinkowski.Paper
