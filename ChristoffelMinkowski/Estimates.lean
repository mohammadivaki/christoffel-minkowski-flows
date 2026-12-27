module

public import ChristoffelMinkowski.Sphere
public import ChristoffelMinkowski.SupportBounds
public import ChristoffelMinkowski.Centered

/-!
# Uniform estimates along a translated flow

Lemmas 4.1–4.3 concern the same evolving family. The constant mixed
integral and the decreasing energy control the inner and outer radii.
Comparison with the resulting balls bounds the integrals of pₖ and pₖ₋₁.
The factors n choose k and n choose (k − 1) account for our use of the
unnormalized elementary symmetric polynomials.
-/

@[expose] public section
noncomputable section

namespace ChristoffelMinkowski.TranslatedFlow

open MeasureTheory Set Metric Spherical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k : ℕ} {φ : Directions n → ℝ} {S : E →L[ℝ] C(Directions n, ℝ)}
    {P : E → C(Directions n, ℝ)} {x z : ℝ → E}
    {K : ℝ → Set (Ambient n)} {C ε : ℝ}

/-- The geometric hypotheses of Lemma 4.2 for bodies translated to the origin. -/
structure BodyComparison (n k : ℕ) (K : ℝ → Set (Ambient n))
    (s p : ℝ → Directions n → ℝ) (C : ℝ) : Prop where
  compact : ∀ t, 0 ≤ t → IsCompact (K t)
  support : ∀ t, 0 ≤ t → Support.IsSupport (K t) (s t)
  initial : ∀ u, 0 < s 0 u
  width_pos : 0 < C
  widths : ∀ t, 0 ≤ t → ∀ u v, Support.width (s t) u ≤ C * Support.width (s t) v
  centroid : ∀ t, 0 ≤ t → Support.CentroidInclusion n (K t) (s t)
  mixed : ∀ t, 0 ≤ t → ∀ R : ℝ, 0 ≤ R → K t ⊆ closedBall 0 R →
    pairing (area n) (s t) (p t) ≤ (area n).real univ * (n.choose k : ℝ) * R^(k+1)

variable (h : TranslatedFlow (area n) k φ S P x z)
    (hk : 0 < k) (hkn : k ≤ n) (hφ : Positive φ)
    (g : BodyComparison n k K (fun t => S (z t)) (fun t => P (z t)) C)
include h hk hφ g

theorem initial_mixed_pos : 0 < pairing (area n) (S (x 0)) (P (x 0)) := by
  have : Nonempty (Directions n) := directions_nonempty _
  rw [← h.mixed_constant hk hφ (le_refl (0 : ℝ)), h.density_eq le_rfl]
  have hs : Positive (S (z 0)) := ⟨(S (z 0)).continuous, g.initial⟩
  exact (hs.mul (h.flow 0 le_rfl).positive).integral_pos _

include hkn

/-- Lemma 4.2 along the translated evolution. -/
theorem support_bounds :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ t : ℝ, 0 ≤ t → closedBall 0 a ⊆ K t ∧
      K t ⊆ closedBall 0 b ∧ ∀ u, S (z t) u ∈ Icc a b := by
  have : Nonempty (Directions n) := directions_nonempty _
  obtain ⟨a, b, ha, hb, hab⟩ := Support.uniform_support_bounds (volume : Measure (Ambient n))
    (T := Ici (0 : ℝ)) (K := fun t => K t) (s := fun t => S (z t))
    (p := fun t => P (z t)) (U := pairing (area n) (S (z 0)) φ)
    (by simp [Ambient]) hkn hφ.cont hφ.pos
    (fun t => g.compact t t.prop) (fun t => g.support t t.prop)
    g.width_pos (fun t => g.widths t t.prop) (fun t => g.centroid t t.prop)
    (fun t => Support.ballComparison_of_inclusion volume (g.support t t.prop) (g.mixed t t.prop))
    (h.initial_mixed_pos hk hφ g) (fun t => (h.mixed_constant hk hφ t.prop).ge)
    (fun t => h.energy_antitone hk hφ (show (0 : ℝ) ∈ Ici (0 : ℝ) from le_rfl) t.prop t.prop)
  exact ⟨a, b, ha, hb, fun t ht => hab ⟨t, ht⟩⟩

/-- Lemma 4.3 together with the bounds on the translated bodies. The
curvature pinching is stated for the reciprocals of the principal radii.
The comparison for the integral of degree k − 1 uses the inner ball. -/
theorem support_multiplier_bounds {r : ℝ → Directions n → Fin n → ℝ}
    (hc : ∀ t, 0 ≤ t → Continuous (r t))
    (hr : ∀ t, 0 ≤ t → ∀ u, PrincipalRadii (S (z t)) u (r t u))
    (hp : ∀ t, 0 ≤ t → ∀ u, P (z t) u = pk k (r t u))
    (hε : 0 < ε)
    (hpin : ∀ t, 0 ≤ t → ∀ u i, ε * (∑ j, (r t u j)⁻¹) ≤ (r t u i)⁻¹)
    (hinner : ∀ t, 0 ≤ t → ∀ j : ℕ, j = k ∨ j = k - 1 →
      ∀ a : ℝ, 0 < a → closedBall 0 a ⊆ K t →
      (area n).real univ * (n.choose j : ℝ) * a^j ≤ ∫ u, pk j (r t u) ∂area n)
    (houter : ∀ t, 0 ≤ t → ∀ b : ℝ, 0 < b → K t ⊆ closedBall 0 b →
      (∫ u, pk k (r t u) ∂area n) ≤ (area n).real univ * (n.choose k : ℝ) * b^k) :
    ∃ a b m M : ℝ, 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      closedBall 0 a ⊆ K t ∧ K t ⊆ closedBall 0 b ∧
      (∀ u, S (z t) u ∈ Icc a b) ∧ multiplier (area n) k (P (x t)) φ ∈ Icc m M := by
  have : Nonempty (Directions n) := directions_nonempty _
  obtain ⟨a, b, ha, hb, hab⟩ := h.support_bounds hk hkn hφ g
  have hvk : 0 < (area n).real univ * (n.choose k : ℝ) :=
    mul_pos measureReal_univ_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  have hv : 0 < (area n).real univ * (n.choose (k - 1) : ℝ) * a^(k - 1) :=
    mul_pos (mul_pos measureReal_univ_pos
      (Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans hkn)))) (pow_pos ha _)
  obtain ⟨m, M, hm, hM, hmM⟩ := multiplier_uniform_bounds (area n)
    (T := Ici (0 : ℝ)) (R := fun t => r t) hk hkn (fun t => hc t t.prop)
    (fun t u => (hr t t.prop u).1) hε (fun t => hpin t t.prop) hφ
    (mul_pos hvk (pow_pos ha k)) (mul_pos hvk (pow_pos hb k)) hv
    (fun t => hinner t t.prop k (.inl rfl) a ha (hab t t.prop).1)
    (fun t => houter t t.prop b hb (hab t t.prop).2.1)
    (fun t => hinner t t.prop (k - 1) (.inr rfl) a ha (hab t t.prop).1)
  refine ⟨a, b, m, M, ha, hb, hm, hM, fun t ht =>
    ⟨(hab t ht).1, (hab t ht).2.1, (hab t ht).2.2, ?_⟩⟩
  rw [← h.density_eq ht, funext (hp t ht)]
  exact hmM ⟨t, ht⟩

end ChristoffelMinkowski.TranslatedFlow
