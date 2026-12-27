module

public import ChristoffelMinkowski.FiniteSupports
public import ChristoffelMinkowski.FinitePinching
public import ChristoffelMinkowski.Asymptotics
public import ChristoffelMinkowski.CurveWidth
public import ChristoffelMinkowski.Stokes

/-!
# Lemmas 4.2 and 4.3 on the finite intervals of existence

We index the estimates by all pairs consisting of a local solution and
a time in its interval of existence. The constants are thus independent
of both the solution and the end time.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {Z : Slice n} {A : SupportSpace E n k}

structure LocalTime (k : ℕ) (φ : Ambient n → ℝ) (Z : Slice n) where
  T : ℝ
  W : ℝ → Slice n
  initial : W 0 = Z
  solution : SolvesOn k φ W 0 T
  t : ℝ
  time : t ∈ Ico 0 T

namespace LocalTime
variable (i : LocalTime k φ Z)
def state := i.W i.t
theorem pos : 0 < i.T := i.time.1.trans_lt i.time.2
theorem solves : SolvesAt k φ i.W i.t := i.solution i.t i.time
end LocalTime

/-- Spatial regularity and the hypotheses at the first contact in §3. -/
structure LocalSupports (A : SupportSpace E n k) (φ : Ambient n → ℝ) (Z : Slice n) : Prop where
  lift : ∀ T : ℝ, 0 < T → ∀ W, W 0 = Z → SolvesOn k φ W 0 T →
    Nonempty (FiniteSupports A W T)
  frames : ∀ T : ℝ, 0 < T → ∀ W, W 0 = Z → SolvesOn k φ W 0 T →
    Nonempty (FiniteFrames k φ W T)

/-- A common set of constants for all finite time intervals. -/
structure SizeBounds (k : ℕ) (φ : Ambient n → ℝ) (Z : Slice n) (P : Continuation.Bounds) : Prop where
  inradius : ∀ i : LocalTime k φ Z, ∃ z, closedBall z (4 * P.δ) ⊆ body i.state
  diameter : ∀ i : LocalTime k φ Z, ∀ z ∈ body i.state, ∀ y, ‖i.state.X y - z‖ ≤ P.D
  pinching : ∀ i : LocalTime k φ Z, ∀ y j, P.ε * (∑ l, i.state.κ y l) ≤ i.state.κ y j
  multiplier_bound : ∀ i : LocalTime k φ Z,
    multiplier (area n) k i.state.p (fun u => φ u.val) ≤ P.M
  multiplier_lower : ∃ m > 0, ∀ i : LocalTime k φ Z,
    m ≤ multiplier (area n) k i.state.p (fun u => φ u.val)
  centered_support : ∀ i : LocalTime k φ Z, ∀ u : Directions n,
    Embedding.support i.state.X u - ⟪centroid (body i.state),u.val⟫ ∈ Icc (4 * P.δ) (P.D / 2)

/-- For plane curves the pinching condition is automatic. We bound the
supports by the cap estimate and then use the conserved mixed integral.
In higher dimensions the pinching alone controls the ratio of widths. -/
private theorem finite_widths {I : Type*} (B : I → WeakLimit.Support (Ambient n) n)
    (K : I → Set (Ambient n)) {f : Directions n → ℝ} {ε L U : ℝ}
    (hk : 0 < k) (hkn : k ≤ n) (hf : Positive f) (hB : ∀ i, (B i).Strict)
    (hε : 0 < ε) (hp : ∀ i, Pinched (B i) ε)
    (hK : ∀ i, IsCompact (K i)) (hz : ∀ i, 0 ∈ K i)
    (hs : ∀ i, Support.IsSupport (K i) (fun u => (B i).s u.val))
    (hL : 0 < L)
    (hl : ∀ i, L ≤ pairing (area n) (fun u => (B i).s u.val) (fun u => pk k ((B i).radii u)))
    (hu : ∀ i, pairing (area n) (fun u => (B i).s u.val) f ≤ U) :
    ∃ C > 0, ∀ i, ∀ u v : Directions n, Support.width (fun x => (B i).s x.val) u ≤
      C * Support.width (fun x => (B i).s x.val) v := by
  by_cases hn : 2 ≤ n
  · obtain ⟨C, hC, hc⟩ := widths_of_pinching hn ε hε
    exact ⟨C, hC, fun i => hc _ (hB i) (hp i)⟩
  have hn' : n = 1 := by omega
  have hk' : k = 1 := by omega
  subst n k
  have : Nonempty (Directions 1) := directions_nonempty _
  obtain ⟨v, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.cont.continuousOn
  let c := Support.capBound (volume : Measure (Ambient 1)) * f v / 2
  have hc : 0 < c := half_pos (mul_pos (Support.capBound_pos _) (hf.pos v))
  let b := max 1 U / c
  have hb : 0 < b := div_pos (zero_lt_one.trans_le (le_max_left _ _)) hc
  refine curve_widths (Newton.stokes 1) B hB hb hL ?_ hl
  intro i u
  obtain ⟨x, hx, he⟩ := (hs i u).1
  have hn : ‖x‖ ≤ b := by
    apply (le_div_iff₀ hc).mpr
    exact (Support.norm_mul_le_energy volume (hf.pos v) hf.cont (fun z => hmin (mem_univ z))
      (hs i) (hK i) (hz i) hx).trans ((hu i).trans (le_max_right _ _))
  exact he.ge.trans ((real_inner_le_norm x u.val).trans (by simpa using hn))

theorem finite_size (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hstart : (lifetimes k φ Z).Nonempty) (hf : LocalSupports A φ Z)
    (hN : GuanMa.NewtonData n) (g h : ℝ) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∃ P : Continuation.Bounds, P.G = g ∧ P.H = h ∧ SizeBounds k φ Z P := by
  have : Nonempty (Directions n) := directions_nonempty _
  let I := LocalTime k φ Z
  obtain ⟨ε, hε, hpin⟩ := finite_pinching hk hkn hd hstart hf.frames
  have hp (i : I) := hpin i.T i.pos i.W i.initial i.solution i.t i.time
  let F (i : I) := (hf.lift i.T i.pos i.W i.initial i.solution).some
  let x (i : I) := (F i).x i.t
  let y (i : I) := A.center (x i)
  choose B hs hev hpk using fun i : I => (F i).ordered i.time i.solves
  have hv (i : I) (u : Directions n) : Embedding.support i.state.X u -
      ⟪centroid (A.J (x i)), u.val⟫ = (B i).s u.val := by
    rw [← hev i, A.center_apply, (F i).represented i.t i.time]
    rfl
  have hpin' (i : I) : Pinched (B i) ε := (pinched_iff (hs i) i.solves (hv i)).mpr (hp i)
  have hφ : Positive (fun u : Directions n => φ u.val) :=
    ⟨continuous_iff_continuousAt.mpr fun u =>
      (hd.smooth u).continuousAt.comp (f := Subtype.val) continuous_subtypeVal.continuousAt,
      hd.positive⟩
  have hsupp (i : I) : Support.IsSupport (A.J (y i)) (A.S (y i)) :=
    ((F i).slice i.time).center_support 0 le_rfl
  have hsup (i : I) : Support.IsSupport (A.J (y i)) (fun u => (B i).s u.val) := by
    rw [← funext (hev i)]; exact hsupp i
  have hcen (i : I) := centroidInclusion (Approximation.compact_body (A.S (y i)).continuous)
    (Approximation.convex_body _) (((F i).slice i.time).inside_center (t := 0) le_rfl)
    (((F i).slice i.time).centroid_zero le_rfl) (hsupp i)
  have hi (i : I) := (F i).integrals hk hkn hd i.initial i.solution i.time
  have hL : 0 < pairing (area n) (Embedding.support Z.X) Z.p := by
    obtain ⟨b, hb, W, h₀, hw⟩ := hstart
    let i : I := ⟨b, W, h₀, hw, 0, le_rfl, hb⟩
    rw [← (hi i).1]
    have h₁ : Positive (A.S (y i)) := ⟨(A.S _).continuous,
      fun u => (B i).positive u |>.trans_eq (hev i u).symm⟩
    have h₂ : Positive i.state.p := ⟨i.state.p.continuous,
      fun u => (pk_pos hkn (hs i u)).trans_eq (hpk i u).symm⟩
    exact (h₁.mul h₂).integral_pos _
  obtain ⟨C, hC, hw⟩ := finite_widths B (fun i => A.J (y i)) hk hkn hφ hs hε hpin'
    (fun i => Approximation.compact_body (A.S _).continuous)
    (fun i => (hcen i).zero_mem (hsupp i)) hsup hL (fun i => by
      have he := (hi i).1.ge
      rw [funext (hev i), funext (hpk i)] at he
      exact he)
    (U := pairing (area n) (Embedding.support Z.X) (fun u => φ u.val)) (fun i => by
      have he := (hi i).2
      rw [funext (hev i)] at he
      exact he)
  have hc (i : I) : ∀ u v, Support.width (A.S (y i)) u ≤ C * Support.width (A.S (y i)) v := by
    rw [show ⇑(A.S (y i)) = _ from funext (hev i)]
    exact hw i
  obtain ⟨a, b, ha, hb, hab⟩ := Support.uniform_support_bounds (volume : Measure (Ambient n))
    (T := I) (K := fun i => A.J (y i)) (s := fun i => A.S (y i))
    (p := fun i => i.state.p) (U := pairing (area n) (Embedding.support Z.X) (fun u => φ u.val))
    (by simp [Ambient]) hkn hφ.cont hφ.pos
    (fun i => Approximation.compact_body (A.S _).continuous) hsupp hC hc hcen
    (fun i => Support.ballComparison_of_inclusion volume (hsupp i) (by
      intro r hr hout
      change pairing _ (A.S (A.center ((F i).x i.t))) (i.W i.t).p ≤ _
      rw [funext (hev i), funext (hpk i)]
      exact mixed_outer hN (fun u j => (hs i u j).le) (hsup i) hkn hr hout))
    hL (fun i => (hi i).1.ge) (fun i => (hi i).2)
  have hvk : 0 < (area n).real univ * (n.choose k : ℝ) :=
    mul_pos measureReal_univ_pos (Nat.cast_pos.mpr (Nat.choose_pos hkn))
  have hv' : 0 < (area n).real univ * (n.choose (k - 1) : ℝ) * a^(k - 1) :=
    mul_pos (mul_pos measureReal_univ_pos
      (Nat.cast_pos.mpr (Nat.choose_pos ((Nat.sub_le _ _).trans hkn)))) (pow_pos ha _)
  obtain ⟨m, M, hm, hM, hmM⟩ := multiplier_uniform_bounds (area n)
    (T := I) (R := fun i => (B i).radii) hk hkn (fun i => (B i).continuous_radii)
    hs hε hpin' hφ (mul_pos hvk (pow_pos ha k)) (mul_pos hvk (pow_pos hb k)) hv'
    (fun i => integral_pk_inner hN (fun u j => (hs i u j).le) (hsup i) hkn ha (hab i).1)
    (fun i => integral_pk_outer hN (fun u j => (hs i u j).le) (hsup i) hkn hb.le (hab i).2.1)
    (fun i => integral_pk_inner hN (fun u j => (hs i u j).le) (hsup i) (by omega) ha (hab i).1)
  let P : Continuation.Bounds := ⟨ε, a / 4, b + b, M, g, h, hε, by positivity,
    add_pos hb hb, hM.le, hg, hh⟩
  have he (i : I) : A.J (x i) = body i.state := by
    unfold x
    rw [SupportSpace.J, (F i).represented _ i.time]
    rfl
  refine ⟨P, rfl, rfl, ?_, ?_, hp, ?_, ⟨m,hm,?_⟩, ?_⟩
  · intro i
    refine ⟨centroid (A.J (x i)), ?_⟩
    rw [show 4 * P.δ = a by dsimp [P]; ring, ← he]
    intro z hz
    have hz' : z - centroid (A.J (x i)) ∈ closedBall 0 a := by
      rwa [mem_closedBall, dist_zero_right, ← dist_eq_norm, ← mem_closedBall]
    have hm := (hab i).1 hz'
    unfold y at hm
    rw [A.centered] at hm
    obtain ⟨w, hw, hwz⟩ := hm
    exact sub_left_inj.mp hwz ▸ hw
  · intro i z hz u
    have hj (w) (hw : w ∈ body i.state) : ‖w - centroid (A.J (x i))‖ ≤ b := by
      apply mem_closedBall_zero_iff.mp
      apply (hab i).2.1
      unfold y
      rw [A.centered]
      exact mem_image_of_mem _ (by rwa [he])
    have hu : i.state.X u ∈ body i.state := fun v =>
      (Embedding.support_max _ v).2 (mem_range_self u)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (centroid (A.J (x i))) _).trans
      (add_le_add (hj _ hu) (by rw [norm_sub_rev]; exact hj _ hz))
  · intro i
    change multiplier (area n) k (i.W i.t).p _ ≤ M
    rw [funext (hpk i)]
    exact (hmM i).2
  · intro i
    change m ≤ multiplier (area n) k (i.W i.t).p _
    rw [funext (hpk i)]
    exact (hmM i).1
  · intro i u
    rw [← he i,hv,← hev,show 4 * P.δ = a by dsimp [P]; ring,
      show P.D / 2 = b by dsimp [P]; ring]
    exact (hab i).2.2 u

end ChristoffelMinkowski.Spherical
