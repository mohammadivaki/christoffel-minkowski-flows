module

public import ChristoffelMinkowski.PaperFinite

/-!
# Lemmas 6.4 and 6.5 for the original solution

Use the circumscribed sphere and the two parabolic estimates on moving
time intervals. The uniform lower bound for F permits a bootstrap on
these intervals. The functions we estimate are the homogeneous extensions
of the supports after translation by the centroids.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {X : C(Directions n, Ambient n)} {t T : ℝ}

def centeredSupport (Z : Slice n) : C(Directions n,ℝ) :=
  Embedding.support Z.X - linear n (centroid (body Z))

theorem global_coordinates (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial (W 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ H : Theory k φ (W 0), CoordinateEstimates k φ H.P W ∧
      Nonempty (SupportPath (Space.model n k hk) W) := by
  obtain ⟨Z,hz,H,hf,hc⟩ :=
    continuation (Short.short_time hk hkn hd) hk hkn hd (hx.initial k)
  obtain ⟨b,hb,V,hV,hv⟩ := H.start
  have he := (hv 0 ⟨le_rfl,hb⟩).eq_of_position (hw 0 le_rfl) ((congrArg Slice.X hV).trans hz)
  have heq : Z = W 0 := hV.symm.trans he
  clear hV
  subst Z
  exact ⟨H,hc.uniform W rfl hw,support_path_of_finite (fun T hT =>
    hf.lift T hT W rfl (fun t ht => hw t ht.1))⟩

theorem lemma_6_4 (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial (W 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ c > 0, ∀ t : ℝ, 0 ≤ t → ∀ y, c ≤ speedF k W t y := by
  obtain ⟨H,hL,_⟩ := global_coordinates hk hkn hd hx hw
  obtain ⟨P,m,U,B,_,_,_,h⟩ := finite_estimates hk hkn hd hx
  obtain ⟨Q,hq⟩ := (local_harnack hk hkn H rfl hw hL.harnack).normal hkn hw
  have hR : 0 < P.D / 2 := half_pos P.diameter_pos
  have hp (t) (ht : 0 ≤ t) : ∃ u, ∃ r : Fin n → ℝ,
      (∀ i, 0 < r i ∧ r i ≤ P.D / 2) ∧ normalSpeed k W t u = (pk k r)^(-(1:ℝ)/k) := by
    have hh := h (t+1) (add_pos_of_nonneg_of_pos ht one_pos) W rfl (fun s hs => hw _ hs.1)
    have hu (u) : centeredSupport (W t) u ≤ P.D / 2 :=
      (hh.support t ⟨ht,lt_add_one _⟩ u).2
    have hs : Prescribed k (centeredSupport (W t)) (W t).p :=
      (hw t ht).density.translate (centroid (body (W t)))
    choose r hr he using hs
    obtain ⟨u,hu'⟩ := LowerSpeed.contact_radii hR (centeredSupport (W t)).continuous hu hr
    exact ⟨u,r u,hu',by rw [normalSpeed,he u]⟩
  obtain ⟨c,hc,hl⟩ := LowerSpeed.uniform_lower_of_contact hkn hR hp hq
  refine ⟨c,hc,fun t ht y => ?_⟩
  obtain ⟨u,hu⟩ : speedF k W t y ∈ range (normalSpeed k W t) := by
    rw [speed_range hkn (hw t ht)]
    exact mem_range_self y
  exact (hl t ht u).trans_eq hu

theorem global_curvatures (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial (W 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    CurvatureRange W := by
  obtain ⟨P,m,U,B,_,_,_,h⟩ := finite_estimates hk hkn hd hx
  obtain ⟨c,hc,hl⟩ := lemma_6_4 hk hkn hd hx hw
  refine ⟨Icc (fun _ => P.ε*c) (fun _ => curvatureFactor P n k * U),isCompact_Icc,
    fun v hv i => (mul_pos P.eps_pos hc).trans_le (hv.1 i),fun t ht y => ?_⟩
  have hh := h (t+1) (add_pos_of_nonneg_of_pos ht one_pos) W rfl (fun s hs => hw _ hs.1)
  have hc' (i) := inv_pos.mp (((hw t ht).radii y).1 i)
  have hκ := curvatureSpeed_comparison hk hkn hc' P.eps_pos (hh.pinching t ⟨ht,lt_add_one _⟩ y)
  exact ⟨fun i => (mul_le_mul_of_nonneg_left (hl t ht y) P.eps_pos.le).trans (hκ i).1,
    (hh.upper t ⟨ht,lt_add_one _⟩ y).2⟩

theorem lemma_6_5 (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ)
    (hx : StrictInitial (W 0).X)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) :
    ∃ (U : Set (Ambient n)) (M : ℕ → ℝ), IsOpen U ∧ sphere (0 : Ambient n) 1 ⊆ U ∧
      (∀ t, 0 ≤ t → ContDiffOn ℝ ∞ (extend (centeredSupport (W t))) U) ∧
      ∀ m t, 0 ≤ t → ∀ w ∈ U,
        ‖iteratedFDeriv ℝ m (extend (centeredSupport (W t))) w‖ ≤ M m := by
  obtain ⟨K,hK,hp,hm⟩ := global_curvatures hk hkn hd hx hw
  obtain ⟨H,hL,⟨F⟩⟩ := global_coordinates hk hkn hd hx hw
  obtain ⟨U,M,ho,hs,hc,hu⟩ := Continuation.lemma_6_5 hk hkn H rfl hw F hK hp hm hL.regularity
    (fun t ht _ _ => angular_of_solution (hw t ht) _)
  have he (t) (ht : 0 ≤ t) : (Space.model n k hk).S (F.z t) = centeredSupport (W t) := by
    ext u
    rw [SupportPath.z,SupportSpace.center_apply,SupportSpace.J,F.represented t ht]
    rfl
  exact ⟨U,M,ho,hs,fun t ht => by rw [← he t ht]; exact hc t ht,
    fun m t ht => by rw [← he t ht]; exact hu m t ht⟩

end ChristoffelMinkowski.Spherical
