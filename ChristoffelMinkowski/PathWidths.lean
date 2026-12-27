module

public import ChristoffelMinkowski.UniformCurvature

/-!
# Widths of the translated bodies

In dimensions at least two we use the width comparison for pinched
hypersurfaces. For curves the pointwise pinching condition is automatic.
In that case we use the inradius and diameter bounds in the hypotheses
of the finite interval estimates.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.SupportPath.Represents
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {W₀ : Slice n} {A : SupportSpace E n k}
    {F : SupportPath A W} {B : ℝ → WeakLimit.Support (Ambient n) n}

theorem widths (G : F.Represents B) (H : Theory k φ W₀) (h₀ : W 0 = W₀)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (hwide : 2 ≤ n → WidthBound n) : Widths B := by
  intro ε hε hpin
  by_cases hn : 2 ≤ n
  · obtain ⟨C, hC, h⟩ := hwide hn ε hε
    exact ⟨C, hC, fun t ht => h (B t) (G.strict t ht) (hpin t ht)⟩
  have : Nonempty (Directions n) := directions_nonempty _
  have hr : 0 < 4 * H.P.δ := mul_pos (by norm_num) H.P.radius_pos
  refine ⟨H.P.D / (4 * H.P.δ), div_pos H.P.diameter_pos hr, fun t ht u v => ?_⟩
  have h := H.geometry (t + 1) (by linarith) W h₀ (fun r hr => hw r hr.1)
  have ht' : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one _⟩
  obtain ⟨z, hz⟩ := h.inradius t ht'
  let s := Embedding.support (W t).X
  have hl := (Curvature.closedBall_iff (s := ⇑s) hr.le (fun _ => Iff.rfl)).mp hz
  have hu (w : Directions n) : s w - ⟪z, w.val⟫ ≤ H.P.D := by
    obtain ⟨y, hy⟩ := (Embedding.support_max (W t).X w).1
    change ⟪(W t).X y, w.val⟫ = s w at hy
    have hh := real_inner_le_norm ((W t).X y - z) w.val
    rw [inner_sub_left, norm_eq_of_mem_sphere, mul_one, hy] at hh
    exact hh.trans (h.diameter t ht' z (hz (mem_closedBall_self hr.le)) y)
  have he (w : Directions n) :
      Support.width (fun p => (B t).s p.val) w = s w + s (-w) := by
    rw [Support.width, ← G.val ht, ← G.val ht, SupportPath.z, A.center_apply, A.center_apply,
      F.represented _ ht, coe_neg_sphere, inner_neg_right]
    change s w - _ + (s (-w) - _) = _
    ring
  have hn := hl (-v)
  have hn' := hu (-u)
  rw [coe_neg_sphere, inner_neg_right] at hn hn'
  rw [he, he]
  calc
    _ ≤ 2 * H.P.D := by linarith [hu u]
    _ = H.P.D / (4 * H.P.δ) * (2 * (4 * H.P.δ)) := by
      rw [mul_left_comm, div_mul_cancel₀ _ hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hl v]) (div_pos H.P.diameter_pos hr).le

end ChristoffelMinkowski.Spherical.SupportPath.Represents
