module

public import ChristoffelMinkowski.SupportBounds
public import ChristoffelMinkowski.Sphere
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral

/-!
# Uniqueness after translation by the centroid

In Section 6 the uniqueness theorem for the Christoffel–Minkowski problem
determines each limiting body up to translation. The volume centroid fixes
this translation. Only compactness and nonempty interior are needed for the
change of variables.
-/

@[expose] public section
noncomputable section

namespace ChristoffelMinkowski.Spherical

open MeasureTheory Set
open scoped RealInnerProductSpace

variable {n : ℕ} {J : Set (Ambient n)} {s : Directions n → ℝ}

/-- The centroid with respect to Euclidean volume. -/
def centroid (J : Set (Ambient n)) : Ambient n :=
  (volume.real J)⁻¹ • ∫ x in J, x ∂volume

theorem centroid_eq_average (J : Set (Ambient n)) :
    centroid J = ⨍ x in J, x ∂volume := (setAverage_eq _ _ _).symm

theorem centroid_translate (hJ : IsCompact J) (hi : (interior J).Nonempty) (c : Ambient n) :
    centroid ((fun x => x + c) '' J) = centroid J + c := by
  have hm : 0 < volume.real J :=
    ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
      (measure_mono interior_subset)).ne' hJ.measure_lt_top.ne
  have hv : volume.real ((fun x => x + c) '' J) = volume.real J := by
    rw [Measure.real, Measure.real, image_add_right, measure_preimage_add_right]
  have hx : IntegrableOn (fun x => x) J volume :=
    continuousOn_id.integrableOn_compact hJ
  have hc : IntegrableOn (fun _ => c) J volume := integrableOn_const hJ.measure_lt_top.ne
  have ht := (measurePreserving_add_right volume c).setIntegral_image_emb
    (MeasurableEquiv.addRight c).measurableEmbedding (fun x => x) J
  rw [integral_add hx hc, setIntegral_const] at ht
  unfold centroid
  rw [hv, ht, smul_add, inv_smul_smul₀ hm.ne']

theorem centroid_sub (hJ : IsCompact J) (hi : (interior J).Nonempty) (c : Ambient n) :
    centroid ((fun x => x - c) '' J) = centroid J - c := by
  simpa only [sub_eq_add_neg] using centroid_translate hJ hi (-c)

theorem centroid_sub_centroid (hJ : IsCompact J) (hi : (interior J).Nonempty) :
    centroid ((fun x => x - centroid J) '' J) = 0 := by
  rw [centroid_sub hJ hi, sub_self]

theorem support_sub_centroid (hs : Support.IsSupport J s) :
    Support.IsSupport ((fun x => x - centroid J) '' J)
      (fun u => s u - ⟪centroid J, (u : Ambient n)⟫) :=
  hs.translate _

/-- Two translates coincide after subtraction of their respective centroids. -/
theorem sub_centroid_translate (hJ : IsCompact J) (hi : (interior J).Nonempty)
    (c : Ambient n) :
    (fun x => x - centroid ((fun z => z + c) '' J)) '' ((fun z => z + c) '' J) =
      (fun x => x - centroid J) '' J := by
  rw [centroid_translate hJ hi, image_image]
  simp only [add_sub_add_right_eq_sub]

variable {E Y : Type*} {K : Set E} {P : E → Y} {body : E → Set (Ambient n)}

/-- The uniqueness theorem up to translation is the hypothesis hafj.
An injective parametrization of bodies with centroid zero then makes P
injective on the set of possible limits. -/
theorem injOn_of_centroid
    (hcompact : ∀ x ∈ K, IsCompact (body x))
    (hinterior : ∀ x ∈ K, (interior (body x)).Nonempty)
    (hcenter : ∀ x ∈ K, centroid (body x) = 0)
    (hinj : InjOn body K)
    (hafj : ∀ x ∈ K, ∀ y ∈ K, P x = P y →
      ∃ c : Ambient n, body y = (fun z => z + c) '' body x) : InjOn P K := by
  intro x hx y hy hxy
  obtain ⟨c, hc⟩ := hafj x hx y hy hxy
  have hcy := hcenter y hy
  rw [hc, centroid_translate (hcompact x hx) (hinterior x hx), hcenter x hx, zero_add] at hcy
  subst c
  apply hinj hx hy
  simpa using hc.symm

/-- A body determines its support function uniquely. -/
theorem injOn_body_of_support {S : E → Directions n → ℝ}
    (hs : ∀ x ∈ K, Support.IsSupport (body x) (S x))
    (hinj : InjOn S K) : InjOn body K := by
  intro x hx y hy he
  apply hinj hx hy
  funext u
  have h := hs x hx u
  rw [he] at h
  exact h.unique (hs y hy u)

end ChristoffelMinkowski.Spherical
