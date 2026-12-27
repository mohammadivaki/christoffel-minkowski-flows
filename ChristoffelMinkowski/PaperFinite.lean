module

public import ChristoffelMinkowski.PaperMonotonicity
public import ChristoffelMinkowski.StrictInitial
public import ChristoffelMinkowski.ShortExistence

/-!
# The estimates of Sections 3 to 5 on finite intervals

The constants are chosen before the local solution and its endpoint.
The comparison for 1/F has an affine upper bound in time. No global
existence or convergence theorem is used.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Continuation

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n}
    {X : C(Directions n, Ambient n)} {t T : ℝ}

/-- The factor in the upper curvature comparison of Lemma 5.2. -/
def curvatureFactor (P : Continuation.Bounds) (n k : ℕ) :=
  (P.ε * (n.choose k : ℝ) ^ (-(1:ℝ)/k))⁻¹

theorem curvatureFactor_pos (hkn : k ≤ n) (P : Continuation.Bounds) :
    0 < curvatureFactor P n k :=
  inv_pos.mpr (mul_pos P.eps_pos
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn)) _))

/-- The conclusions of Proposition 3.1, Lemmas 4.2 and 4.3 and
Lemmas 5.1 to 5.3 with the same constants on every finite interval. -/
structure FiniteEstimates (k : ℕ) (φ : Ambient n → ℝ)
    (P : Continuation.Bounds) (m U B : ℝ) (W : ℝ → Slice n) (T : ℝ) : Prop where
  pinching : ∀ t ∈ Ico 0 T, ∀ y i,
    P.ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i
  support : ∀ t ∈ Ico 0 T, ∀ u : Directions n,
    Embedding.support (W t).X u - ⟪centroid (body (W t)),u.val⟫ ∈ Icc (4 * P.δ) (P.D / 2)
  inradius : ∀ t ∈ Ico 0 T, ∃ z, closedBall z (4 * P.δ) ⊆ body (W t)
  global_term : ∀ t ∈ Ico 0 T, multiplier (area n) k (W t).p (fun u => φ u.val) ∈ Icc m P.M
  ball : ∀ a ∈ Ico 0 T, ∀ δ > 0, ∀ z, closedBall z (4 * δ) ⊆ body (W a) →
    ∀ t ∈ Ico a (min (a + 6 * δ^2 / P.ε⁻¹) T), closedBall z (2 * δ) ⊆ body (W t)
  upper : ∀ t ∈ Ico 0 T, ∀ y, speedF k W t y ≤ U ∧
    ∀ i, (W t).κ y i ≤ curvatureFactor P n k * U
  lower : ∀ t ∈ Ico 0 T, ∀ y,
    1 / (B + P.M * P.H * curvatureFactor P n k * t) ≤ speedF k W t y

theorem finite_estimates (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hx : StrictInitial X) :
    ∃ (P : Continuation.Bounds) (m U B : ℝ), 0 < m ∧ 0 < U ∧ 0 < B ∧
      ∀ T > 0, ∀ W : ℝ → Slice n, (W 0).X = X → SolvesOn k φ W 0 T →
        FiniteEstimates k φ P m U B W T := by
  obtain ⟨Z,hz,P,⟨b,hb,V,hV,hv⟩,hf,hs,ha⟩ :=
    initial_estimates (Short.short_time hk hkn hd) hk hkn hd (hx.initial k)
  obtain ⟨m,hm,hμ⟩ := hs.multiplier_lower
  have := directions_nonempty n
  have g := hs.geometry hkn hk hd hf ha b hb V hV hv
  have ht : (0:ℝ) ∈ Ico 0 b := ⟨le_rfl,hb⟩
  have hi : ContinuousOn (fun y => speedF k V 0 y) univ :=
    g.continuous.comp (f := fun y : Directions n => ((0 : ℝ),y))
      (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht,mem_univ x⟩)
  have hpos (y) : 0 < speedF k V 0 y :=
    curvatureSpeed_pos k (fun i => inv_pos.mp (((hv 0 ht).radii y).1 i))
  have hr : ContinuousOn (fun y => 1 / speedF k V 0 y) univ :=
    continuousOn_const.div hi fun y _ => (hpos y).ne'
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hi
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hr
  let c := P.δ ^ 2 * P.ε
  let Q := P.quadratic n k
  let U := max (max (speedF k V 0 y / P.δ) (Q/c))
    (max (1 / (P.duration / 2)) ((Q+1)/c)) * P.D
  let B := 1 / speedF k V 0 u
  refine ⟨P,m,max 1 U,B,hm,zero_lt_one.trans_le (le_max_left _ _),
    one_div_pos.mpr (hpos u),?_⟩
  intro T hT W hx₀ hw
  have he : W 0 = V 0 := (hw 0 ⟨le_rfl,hT⟩).eq_of_position (hv 0 ht)
    (hx₀.trans ((congrArg Slice.X hV).trans hz).symm)
  have h₀ := he.trans hV
  have G := hs.geometry hkn hk hd hf ha T hT W h₀ hw
  let I (r) (h : r ∈ Ico 0 T) : LocalTime k φ Z := ⟨T,W,h₀,hw,r,h⟩
  have hu₀ (x) : speedF k W 0 x ≤ speedF k V 0 y := by
    unfold speedF
    rw [he]
    exact hy (mem_univ x)
  have hl₀ (x) : 1 / speedF k W 0 x ≤ B := by
    unfold speedF
    rw [he]
    exact hu (mem_univ x)
  refine ⟨G.pinching,fun r h => hs.centered_support (I r h),G.inradius,
    fun r h => ⟨hμ (I r h),hs.multiplier_bound (I r h)⟩,
    fun _ h _ hδ _ hz => G.interior_ball hw hk hkn h hδ hz,?_,?_⟩
  · intro r h x
    have hh : speedF k W r x ≤ max 1 U :=
      (G.upper_bound hw hk hkn hu₀ r h x).trans (le_max_right _ _)
    refine ⟨hh,fun j => ?_⟩
    have hκ (i) := inv_pos.mp (((hw r h).radii x).1 i)
    exact (curvatureSpeed_comparison hk hkn hκ P.eps_pos (G.pinching r h x) j).2.trans
      (mul_le_mul_of_nonneg_left hh (curvatureFactor_pos hkn P).le)
  · intro r h x
    have hsub : Icc (0:ℝ) r ⊆ Ico 0 T := fun _ h' => ⟨h'.1,h'.2.trans_lt h.2⟩
    exact Curvature.lemma_5_3 (V := Ambient n) hk hkn P.eps_pos P.hess_nonneg
      (fun s h' v => curvatureSpeed_pos k
        (fun i => inv_pos.mp (((hw s (hsub h')).radii v).1 i)))
      (G.continuous.mono (prod_mono hsub Subset.rfl)) hl₀
      (fun s h' v _ => (G.point s ⟨h'.1,h'.2.trans_lt h.2⟩ v).map
        PointData.toReciprocalData) r ⟨h.1,le_rfl⟩ x

/-- Lemma 5.3 with constants chosen before the local solution. -/
theorem FiniteEstimates.compact_cone {P : Continuation.Bounds} {m U B : ℝ} (hkn : k ≤ n)
    (hB : 0 < B) (hT : 0 < T) (hk : 0 < k) (hw : SolvesOn k φ W 0 T)
    (h : FiniteEstimates k φ P m U B W T) :
    ∃ c > 0, (∀ t ∈ Ico 0 T, ∀ y, c ≤ speedF k W t y) ∧
      ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧
        ∀ t ∈ Ico 0 T, ∀ y, (W t).κ y ∈ K := by
  let C := P.M * P.H * curvatureFactor P n k
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg P.multiplier_nonneg P.hess_nonneg)
    (curvatureFactor_pos hkn P).le
  let c := 1 / (B + C*T)
  have hc : 0 < c := by unfold c; positivity
  have hF (t) (ht : t ∈ Ico 0 T) (y) : c ≤ speedF k W t y :=
    (one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg hB (mul_nonneg hC ht.1))
      (add_le_add_right (mul_le_mul_of_nonneg_left ht.2.le hC) _)).trans (h.lower t ht y)
  refine ⟨c,hc,hF,Icc (fun _ => P.ε*c) (fun _ => curvatureFactor P n k * U),
    isCompact_Icc,fun v hv i => (mul_pos P.eps_pos hc).trans_le (hv.1 i),
    fun t ht y => ⟨fun i => ?_,(h.upper t ht y).2⟩⟩
  have hκ (j) := inv_pos.mp (((hw t ht).radii y).1 j)
  exact (mul_le_mul_of_nonneg_left (hF t ht y) P.eps_pos.le).trans
    (curvatureSpeed_comparison hk hkn hκ P.eps_pos (h.pinching t ht y) i).1

/-- Remark 3.3. If the motion is still smooth at a finite endpoint,
a limiting vector of principal curvatures cannot lie on the boundary
of the positive cone. -/
theorem strict_at_endpoint (hk : 0 < k) (hkn : k ≤ n)
    (hd : WeakLimit.StrictData (area n) k φ) (hx : StrictInitial X)
    (hT : 0 < T) (h₀ : (W 0).X = X) (hw : SolvesOn k φ W 0 T)
    {κ : Fin n → ℝ} (y : ℝ → Directions n)
    (hlim : Tendsto (fun r => (W r).κ (y r)) (𝓝[<] T) (𝓝 κ)) :
    ∀ i, 0 < κ i := by
  obtain ⟨P,m,U,B,_,_,hB,h⟩ := finite_estimates hk hkn hd hx
  obtain ⟨_,_,_,K,hK,hp,hm⟩ := (h T hT W h₀ hw).compact_cone hkn hB hT hk hw
  refine hp _ (hK.isClosed.mem_of_tendsto hlim ?_)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
    with r hr hs
  exact hm r ⟨le_of_lt hs,hr⟩ (y r)

end ChristoffelMinkowski.Spherical
