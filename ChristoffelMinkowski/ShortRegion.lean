module

public import ChristoffelMinkowski.ShortInitial

/-!
# Uniform parabolicity at the initial support function

The lower bounds for the matrix of radii give a common positive lower
bound for its area density. Compactness then controls the factor in front
of the Newton tensor.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff NNReal

namespace ChristoffelMinkowski.Short

open Spherical Spherical.Newton TauCeti TauCeti.ParabolicSpaceTime

variable {α : ℝ≥0} {T c C d M : ℝ} {n k j : ℕ} {s f : Ambient n → ℝ}

def floorDensity (n k : ℕ) (c : ℝ) := pk k (fun _ : Fin n => c)

def region (n k : ℕ) (d M : ℝ) :=
  {z : State n | ‖z‖ ≤ M ∧ d ≤ polynomial k z}

theorem floor_pos (hkn : k ≤ n) (hc : 0 < c) : 0 < floorDensity n k c :=
  pk_pos hkn fun _ => hc

theorem region_compact (n k : ℕ) (d M : ℝ) : IsCompact (region n k d M) := by
  apply (isCompact_closedBall (0 : State n) M).of_isClosed_subset
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (polynomial_smooth k).continuous)
  · intro z hz
    rw [mem_closedBall,dist_zero_right]; exact hz.1

theorem frame_unit {u : Directions n} {a : Fin n → Ambient n} (ha : Frame u.val a)
    (i : Fin n) : ‖a i‖ = 1 := by
  have hh := ha.orth i i
  rw [real_inner_self_eq_norm_sq,ite_eq_left rfl] at hh
  nlinarith [norm_nonneg (a i)]

theorem Data.principal (h : Data k c C s f) (u : Directions n) :
    ∃ (a : Fin n → Ambient n) (r : Fin n → ℝ), Frame u.val a ∧
      (fun i l => form s u.val (a i) (a l)) = diag r ∧ (∀ i, c ≤ r i) := by
  obtain ⟨r,hr⟩ := h.radii u
  obtain ⟨a,ha,he⟩ := Newton.principal_form h.smooth.sphere hr
  refine ⟨a,r,ha,he,fun i => ?_⟩
  let v : Directions n := ⟨a i,by rw [mem_sphere,dist_zero_right,frame_unit ha i]⟩
  have hi : form s u.val (a i) (a i) = r i := by
    simpa [diag] using congrFun (congrFun he i) i
  exact (h.strict u v (ha.normal i)).trans_eq hi

theorem Data.floor (h : Data k c C s f) (hc : 0 ≤ c) (x : Directions n) :
    floorDensity n k c ≤ polynomial k (state s x.val) := by
  obtain ⟨a,r,ha,he,hr⟩ := h.principal x
  cases k with
  | zero => simp [floorDensity,polynomial]
  | succ j =>
    rw [polynomial_diag j ha he]
    exact pk_mono _ (fun _ => hc) hr

theorem coefficient_floor (hjn : j+1 ≤ n) (hc : 0 < c) :
    ∃ b : ℝ, 0 < b ∧ ∀ r : Fin n → ℝ, (∀ i, c ≤ r i) → ∀ i, b ≤ coeff j r i := by
  let x := fun _ : Fin n => c
  have hp (i : Fin n) : 0 < coeff j x i := by
    apply NewtonInequality.P_pos _ (fun _ => hc)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (coeff j x)
    ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  refine ⟨coeff j x m,hp m,fun r hr i => (hm i (Finset.mem_univ _)).trans ?_⟩
  unfold coeff NewtonInequality.P x
  apply Finset.sum_le_sum
  intro t _
  exact Finset.prod_le_prod₀ (fun _ _ => hc.le) (fun p _ => hr p)

theorem factor_floor (n : ℕ) (hk : 0 < k) (hd : 0 < d) (M : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ region n k d M, b ≤ factor k (polynomial k z) := by
  rcases (region n k d M).eq_empty_or_nonempty with he|hne
  · exact ⟨1,one_pos,by simp [he]⟩
  have hp (z) (hz : z ∈ region n k d M) := hd.trans_le hz.2
  have h : ContinuousOn (fun z => factor k (polynomial k z)) (region n k d M) := by
    intro z hz
    exact (continuousWithinAt_const.mul ((polynomial_smooth _).continuous.continuousWithinAt.rpow_const
      (Or.inl (hp z hz).ne'))).neg
  obtain ⟨z,hz,hmin⟩ := (region_compact n k d M).exists_isMinOn hne h
  exact ⟨_,factor_pos hk (hp z hz),fun _ hx => hmin hx⟩

theorem region_bounds {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : State n → Y} (hd : 0 < d) (M : ℝ)
    (hF : ∀ z, 0 < polynomial k z → ContDiffAt ℝ ∞ F z) :
    ∃ B : ℝ, 0 < B ∧ (∀ z ∈ region n k d M, ‖F z‖ ≤ B) ∧
      ∀ z ∈ region n k d M, ∀ w ∈ region n k d M, dist (F z) (F w) ≤ B * dist z w := by
  have hc := region_compact n k d M
  have hs : ContinuousOn F (region n k d M) :=
    fun z hz => (hF z (hd.trans_le hz.2)).continuousAt.continuousWithinAt
  have hl : LocallyLipschitzOn (region n k d M) F := by
    intro z hz
    obtain ⟨K,s,hm,hk⟩ := ((hF z (hd.trans_le hz.2)).of_le
      (show 1 ≤ (∞:ℕ∞ω) by simp)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hm,hk⟩
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hs
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hl
  refine ⟨max A ((B:ℝ)+1),(show 0 < (B:ℝ)+1 by positivity).trans_le (le_max_right _ _),
    fun z hz => (hA z hz).trans (le_max_left _ _),fun z hz w hw => ?_⟩
  exact (hB.dist_le_mul z hz w hw).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) dist_nonneg)


structure Trace (s : Ambient n → ℝ) (M : ℝ) (Z : States n α T) : Prop where
  value : ∀ p, Z p = state s p.val.space.val
  bound : ‖Z‖ ≤ M

theorem Trace.mem {Z : States n α T} (h : Trace s M Z) (hT : 0 < T)
    (hs : Data k c C s f) (hc : 0 ≤ c) (x : Directions n) :
    state s x.val ∈ region n k (floorDensity n k c) M := by
  refine ⟨?_,hs.floor hc x⟩
  have he := (Z.norm_apply_le (slabMk x (initial hT))).trans h.bound
  rwa [h.value,space_slabMk] at he

theorem Trace.holder {Z : States n α T} (h : Trace s M Z) (hT : 0 < T)
    (x y : Directions n) :
    dist (state s x.val) (state s y.val) ≤ M * dist x y ^ (α:ℝ) := by
  have hh := hdist Z (slabMk x (initial hT)) (slabMk y (initial hT))
  rw [h.value,h.value,slab_dist,space_slabMk,space_slabMk,time_slabMk,time_slabMk,
    sub_self,abs_zero,Real.sqrt_zero,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h.bound (by positivity))

theorem uniform_symbol (hkn : k ≤ n) (hk : 0 < k) (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ l N : ℝ, 0 < l ∧ 0 < N ∧ ∀ {α : ℝ≥0} {T : ℝ}, 0 < T →
      ∀ {C : ℝ} {s f : Ambient n → ℝ}, Data k c C s f →
      ∀ Z : States n α T, Trace s M Z →
      ∃ A : Directions n → Array n, Symbol α l N A ∧ Linearized k s A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hd := floor_pos hkn hc
  obtain ⟨b,hb,hb'⟩ := coefficient_floor hkn hc
  obtain ⟨e,he,he'⟩ := factor_floor n hk hd M
  obtain ⟨B,hB,hB',hH⟩ := region_bounds hd M (F := matrix (n := n) j)
    (fun _ hz => matrix_smooth j hz)
  refine ⟨e * b,B + B * M,mul_pos he hb,by positivity,?_⟩
  intro α T hT C s f hs Z hz
  let A := fun x : Directions n => matrix j (state s x.val)
  have hm := hz.mem hT hs hc.le
  have hrep (x : Directions n) :
      ∃ (a : Fin n → Ambient n) (r : Fin n → ℝ), Frame x.val a ∧
        (fun i l => form s x.val (a i) (a l)) = diag r ∧ 0 < pk (j+1) r ∧
        (∀ i, e * b ≤ coefficients j r i) ∧ A x = weighted a (coefficients j r) := by
    obtain ⟨a,r,ha,hA,hr⟩ := hs.principal x
    have hp := pk_pos hkn (fun i => hc.trans_le (hr i))
    have hg := he' _ (hm x)
    rw [polynomial_diag j ha hA] at hg
    exact ⟨a,r,ha,hA,hp,fun i => mul_le_mul hg (hb' r hr i) hb.le (he.le.trans hg),
      matrix_representation j ha hA⟩
  refine ⟨A,⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro x ξ
    obtain ⟨a,r,ha,_,_,hp,hA⟩ := hrep x
    rw [hA]
    exact weighted_lower ha hp ξ
  · intro x i m
    have hu : ‖A x‖ ≤ B := hB' _ (hm x)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ i).trans
      (hu.trans (le_add_of_nonneg_right (by positivity))))
  · intro x y i m
    have hu : dist (A x) (A y) ≤ B * (M * dist x y ^ (α:ℝ)) :=
      (hH _ (hm x) _ (hm y)).trans (mul_le_mul_of_nonneg_left (hz.holder hT x y) hB.le)
    rw [← mul_assoc,dist_eq_norm] at hu
    change ‖(A x - A y) i m‖ ≤ _
    exact (norm_le_pi_norm _ m).trans ((norm_le_pi_norm _ i).trans
      (hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (by positivity))))
  · intro x
    obtain ⟨a,r,ha,_,_,hp,hA⟩ := hrep x
    exact ⟨a,coefficients j r,ha,fun i => (mul_pos he hb).le.trans (hp i),hA⟩
  · intro x g hg
    obtain ⟨a,r,ha,hA,hp,_⟩ := hrep x
    exact angular_rate j ((hs.smooth.sphere x).of_le (by simp)) hg ha hA hp

end ChristoffelMinkowski.Short

