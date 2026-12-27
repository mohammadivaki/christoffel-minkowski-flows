module

public import ChristoffelMinkowski.GuanMa
public import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strong minimum principle in the proof of Guan and Ma

We use a spherical cap in the positivity set that touches the zero set.
On the outer annulus of this cap we compare the function with an exponential
of the ambient height. The squared chordal distance from the center c is
twice 1 − ⟪c,u⟫. In particular this is the usual exponential barrier for a
tangent ball, up to a constant factor. The differential inequality is only
needed at a minimum of the difference.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.GuanMa
open Spherical Homotopy
variable {n k : ℕ} {S : WeakLimit.Support (Ambient n) n}

section Ellipticity
open Finset

/-- Differentiate each monomial in the direction of a single radius. -/
theorem pk_partial (k : ℕ) (r : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (pk k) r (Pi.single i 1) =
      ∑ T ∈ univ.powersetCard k, ∑ j ∈ T,
        (∏ m ∈ T.erase j, r m) * (Pi.single i 1 : Fin n → ℝ) j := by
  let v : Fin n → ℝ := Pi.single i 1
  have hr : HasDerivAt (fun t : ℝ => r + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add r
  have hf : HasFDerivAt (pk k) (fderiv ℝ (pk k) r) (r + (0 : ℝ) • v) := by
    simpa using (differentiable_pk k r).hasFDerivAt
  have h (T : Finset (Fin n)) :
      HasDerivAt (fun t : ℝ => ∏ j ∈ T, (r + t • v) j)
        (∑ j ∈ T, (∏ m ∈ T.erase j, r m) * v j) 0 := by
    have h' (j) : HasDerivAt (fun t : ℝ => (r + t • v) j) (v j) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v j)).const_add (r j)
    simpa only [zero_smul, add_zero, smul_eq_mul] using
      HasDerivAt.fun_finsetProd (u := T) (f := fun j (t : ℝ) => (r + t • v) j)
        (f' := v) (fun j _ => h' j)
  have hc := hf.comp_hasDerivAt 0 hr
  simp only [Function.comp_def, pk] at hc
  exact hc.unique (HasDerivAt.fun_sum (u := univ.powersetCard k) fun T _ => h T)

/-- Positivity of pₖ on the closed positive cone gives strict positivity
of every diagonal coefficient of the linearization. -/
theorem pk_partial_pos (hk : 0 < k) {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hp : 0 < pk k r) (i : Fin n) :
    0 < fderiv ℝ (pk k) r (Pi.single i 1) := by
  unfold pk at hp
  obtain ⟨T, hm, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  have hc := (mem_powersetCard.mp hm).2
  have hsub : ∃ U ⊆ T, i ∉ U ∧ U.card + 1 = k := by
    by_cases hi : i ∈ T
    · exact ⟨T.erase i, erase_subset _ _, notMem_erase _ _, by
        rw [card_erase_of_mem hi, hc, Nat.sub_add_cancel hk]⟩
    · obtain ⟨j, hj⟩ := card_pos.mp (hc.symm ▸ hk : 0 < T.card)
      exact ⟨T.erase j, erase_subset _ _, fun h => hi (mem_of_mem_erase h), by
        rw [card_erase_of_mem hj, hc, Nat.sub_add_cancel hk]⟩
  obtain ⟨U, hU, hi, hcard⟩ := hsub
  have hn (T : Finset (Fin n)) (j : Fin n) :
      0 ≤ (∏ m ∈ T.erase j, r m) * (Pi.single i 1 : Fin n → ℝ) j :=
    mul_nonneg (prod_nonneg fun m _ => hr m) (by simp [Pi.single_apply]; split <;> simp)
  rw [pk_partial]
  refine sum_pos' (fun T _ => sum_nonneg fun j _ => hn T j)
    ⟨insert i U, mem_powersetCard.mpr ⟨subset_univ _, (card_insert_of_notMem hi).trans hcard⟩,
      sum_pos' (fun j _ => hn _ j) ⟨i, mem_insert_self _ _, ?_⟩⟩
  rw [erase_insert hi, Pi.single_eq_same, mul_one]
  exact prod_pos fun j hj => (hr j).lt_of_ne (prod_ne_zero_iff.mp ht j (hU hj)).symm

/-- Uniform ellipticity follows from continuity of the ordered radii
and compactness, including at a change of principal frame. -/
theorem ellipticity (hk : 0 < k) (hs : ∀ u i, 0 ≤ S.radii u i) (had : Admissible k S) :
    ∃ a b : ℝ, 0 < a ∧ ∀ u i, fderiv ℝ (pk k) (S.radii u) (Pi.single i 1) ∈ Icc a b := by
  let f (z : Directions n × Fin n) := fderiv ℝ (pk k) (S.radii z.1) (Pi.single z.2 1)
  have hc : Continuous f :=
    (((contDiff_pk k).continuous_fderiv (by simp)).comp
      (S.continuous_radii.comp continuous_fst)).clm_apply
      ((continuous_of_discreteTopology (f := fun i : Fin n =>
        (Pi.single i 1 : Fin n → ℝ))).comp continuous_snd)
  have hp (z) : 0 < f z := pk_partial_pos hk (hs z.1) (had z.1 k hk le_rfl) z.2
  by_cases hn : Nonempty (Fin n)
  · let _ : Nonempty (Directions n) := directions_nonempty _
    obtain ⟨p, _, hm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
    obtain ⟨q, _, hM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    exact ⟨f p, f q, hp p, fun u i =>
      ⟨hm (Set.mem_univ (u, i)), hM (Set.mem_univ (u, i))⟩⟩
  · exact ⟨1, 1, one_pos, fun _ i => (hn ⟨i⟩).elim⟩

end Ellipticity

namespace Barrier
variable {w : Directions n → ℝ} {a b C D α δ β γ : ℝ} {c u : Directions n}

def height (c u : Directions n) : ℝ := ⟪c.val, u.val⟫

theorem height_continuous (c : Directions n) : Continuous (height c) :=
  continuous_const.inner continuous_subtypeVal

@[simp] theorem height_self (c : Directions n) : height c c = 1 := by
  rw [height, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]

theorem height_le_one (c u : Directions n) : height c u ≤ 1 := by
  simpa only [height, norm_eq_of_mem_sphere, one_mul] using real_inner_le_norm c.val u.val

theorem height_lt_one (h : c ≠ u) : height c u < 1 := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (show c.val ≠ u.val from
    fun he => h (Subtype.ext he))))
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere] at hp
  unfold height
  linarith

/-- A cap of positive values with a boundary point in the zero set.
The center is chosen close enough to a zero that the cap is smaller
than a hemisphere. -/
theorem tangent_cap (hn : 0 < n) (hw : Continuous w)
    (h₀ : ∀ u, 0 ≤ w u) (hz : ∃ u, w u = 0) (hp : ∃ u, 0 < w u) :
    ∃ (c z : Directions n), w z = 0 ∧ 0 < height c z ∧ height c z < 1 ∧
      ∀ u, height c z < height c u → 0 < w u := by
  have hdim : 1 < Module.finrank ℝ (Ambient n) := by
    simp [Ambient, hn]
  let _ : ConnectedSpace (Directions n) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank hdim) 0 zero_le_one)
  let P := {u | 0 < w u}
  have ho : IsOpen P := isOpen_lt continuous_const hw
  have hne : (frontier P).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro he
    rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr he) with h | h
    · obtain ⟨y, hy⟩ := hp
      exact Set.notMem_empty y (h ▸ (show y ∈ P from hy))
    · obtain ⟨y, hy⟩ := hz
      have hy' : y ∈ P := h.symm ▸ mem_univ y
      exact (lt_irrefl _ (hy ▸ (show 0 < w y from hy')))
  obtain ⟨x, hx⟩ := hne
  have hx₀ : w x = 0 := le_antisymm (not_lt.mp fun h => hx.2 (ho.interior_eq.symm ▸
    (show x ∈ P from h))) (h₀ _)
  have hc : {y : Directions n | 0 < height x y} ∈ 𝓝 x :=
    (height_continuous x).continuousAt.preimage_mem_nhds (lt_mem_nhds (by simp))
  obtain ⟨c, hxc, hpc⟩ := mem_closure_iff_nhds.mp hx.1 _ hc
  have hm : 0 < height c x := by rw [height, real_inner_comm]; exact hxc
  let Z := {u | w u = 0}
  have hZ : IsCompact Z := (isClosed_eq hw continuous_const).isCompact
  obtain ⟨z, (hz : w z = 0), hmax⟩ :=
    hZ.exists_isMaxOn ⟨x, hx₀⟩ (height_continuous c).continuousOn
  have hc' : c ≠ z := fun h => (show 0 < w c from hpc).ne (by rw [h, hz])
  refine ⟨c, z, hz, hm.trans_le (hmax hx₀), height_lt_one hc', fun u hu => ?_⟩
  exact (h₀ u).lt_of_ne fun he => hu.not_ge (hmax he.symm)

def barrier (c : Directions n) (α β δ : ℝ) (u : Directions n) : ℝ :=
  δ * (Real.exp (α * height c u) - Real.exp (α * β))

/-- The comparison has a nonpositive minimum in the outer annulus.
On the cap of height at least γ we take the barrier strictly below w. -/
theorem contact (hw : Continuous w) (h₀ : ∀ u, 0 ≤ w u) {z : Directions n}
    (hz : w z = 0) (hβ : height c z = β) (hγ : β < γ) (hγ' : γ < 1)
    (hp : ∀ u, β < height c u → 0 < w u) (hα : 0 < α) :
    ∃ (δ : ℝ) (u : Directions n), 0 < δ ∧ β ≤ height c u ∧ height c u < γ ∧
      w u ≤ barrier c α β δ u ∧
      ∀ y, w u - barrier c α β δ u ≤ w y - barrier c α β δ y := by
  let K := {y | γ ≤ height c y}
  have hK : IsCompact K := (isClosed_le continuous_const (height_continuous c)).isCompact
  obtain ⟨p, (hpK : γ ≤ height c p), hm⟩ :=
    hK.exists_isMinOn ⟨c, by change γ ≤ height c c; simpa using hγ'.le⟩ hw.continuousOn
  have hp₀ := hp p (hγ.trans_le hpK)
  let δ := w p / (2 * Real.exp α)
  have hδ : 0 < δ := by unfold δ; positivity
  have hb : Continuous (barrier c α β δ) :=
    continuous_const.mul ((continuous_const.mul (height_continuous c)).rexp.sub continuous_const)
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn ⟨z, mem_univ _⟩ (hw.sub hb).continuousOn
  have hmin (y) : w u - barrier c α β δ u ≤ w y - barrier c α β δ y := hu (mem_univ y)
  have hle : w u ≤ barrier c α β δ u := sub_nonpos.mp (by simpa [hz, barrier, hβ] using hmin z)
  refine ⟨δ, u, hδ, ?_, ?_, hle, hmin⟩
  · have hpos : 0 ≤ δ * (Real.exp (α * height c u) - Real.exp (α * β)) :=
      (h₀ u).trans hle
    exact le_of_mul_le_mul_left (Real.exp_le_exp.mp
      (sub_nonneg.mp (nonneg_of_mul_nonneg_right hpos hδ))) hα
  · by_contra! h
    have hu' : w p ≤ w u := hm h
    have hh : barrier c α β δ u ≤ δ * Real.exp α := by
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (Real.exp_pos _).le).trans
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hα.le (height_le_one c u)))) hδ.le
    have he : δ * Real.exp α = w p / 2 := by unfold δ; field_simp
    linarith

/-- Components of the gradient of height in an arbitrary tangent frame. -/
theorem sum_height_sq (c u : Directions n) (e : OrthonormalBasis (Fin n) ℝ (Tangent u))
    (v : Fin n → Directions n) (he : ∀ i, (e i).val = (v i).val) :
    (∑ i, height c (v i) ^ 2) = 1 - height c u ^ 2 := by
  have hperp : ⟪u.val, c.val - height c u • u.val⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere, one_pow, mul_one, height, real_inner_comm, sub_self]
  let z : Tangent u := ⟨_, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hperp⟩
  have hp (i) : ⟪e i, z⟫ = height c (v i) := by
    change ⟪(e i).val, c.val - height c u • u.val⟫ = _
    have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm u.val (e i).val, h,
      mul_zero, sub_zero, he, real_inner_comm]
    rfl
  simp_rw [← hp, e.sum_sq_inner_right]
  change ‖c.val - height c u • u.val‖ ^ 2 = _
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere, norm_smul, norm_eq_of_mem_sphere,
    real_inner_smul_right, Real.norm_eq_abs, mul_one, sq_abs, height]
  ring

/-- The first and second derivative tests at a minimum of the difference
between w and the exponential barrier. -/
theorem derivatives {v : Directions n} {ho : ⟪u.val, v.val⟫ = 0} {g H : ℝ}
    (hm : ∀ y, w u - barrier c α β δ u ≤ w y - barrier c α β δ y)
    (hd : ∃ d : ℝ → ℝ, d 0 = g ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun r => w (circle u v ho r)) (d t) t) ∧
      HasDerivAt d H 0) :
    g = δ * Real.exp (α * height c u) * α * height c v ∧
    δ * Real.exp (α * height c u) * α * (α * height c v ^ 2 - height c u) ≤ H := by
  obtain ⟨d, hg, hd, hd'⟩ := hd
  let h (t) := height c (circle u v ho t)
  let p (t) := -Real.sin t * height c u + Real.cos t * height c v
  have hzero : circle u v ho 0 = u := by ext; simp [circle]
  have h₀ : h 0 = height c u := by simp [h, hzero]
  have p₀ : p 0 = height c v := by simp [p]
  have hh (t) : HasDerivAt h (p t) t := by
    simpa only [h, p, height, circle, inner_add_right, real_inner_smul_right] using!
      (((Real.hasDerivAt_cos t).mul_const (height c u)).add
        ((Real.hasDerivAt_sin t).mul_const (height c v)))
  have hp : HasDerivAt p (-height c u) 0 := by
    simpa [p] using! (((Real.hasDerivAt_sin 0).neg.mul_const (height c u)).add
      ((Real.hasDerivAt_cos 0).mul_const (height c v)))
  let B (t) := barrier c α β δ (circle u v ho t)
  let b (t) := δ * (Real.exp (α * h t) * (α * p t))
  have hb (t) : HasDerivAt B (b t) t :=
    ((((hh t).const_mul α).exp.sub_const (Real.exp (α * β))).const_mul δ)
  have hb' : HasDerivAt b (δ * Real.exp (α * height c u) * α *
      (α * height c v ^ 2 - height c u)) 0 := by
    refine ((((hh 0).const_mul α).exp.mul (hp.const_mul α)).const_mul δ).congr_deriv ?_
    rw [h₀, p₀]
    ring
  let f (t) := w (circle u v ho t) - B t
  have hf (t) : f 0 ≤ f t := by simpa only [f, B, hzero] using hm (circle u v ho t)
  have hdf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (d t - b t) t :=
    hd.mono fun t ht => ht.sub (hb t)
  have hmin : IsLocalMin f 0 := Eventually.of_forall hf
  have hfirst := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hdf.self_of_nhds)
  refine ⟨?_, sub_nonneg.mp (WeakLimit.second_nonneg hf hdf (hd'.sub hb'))⟩
  rw [← hg, hfirst]
  unfold b
  rw [h₀, p₀]
  ring

/-- For sufficiently large exponent the positive second derivative
in the radial direction dominates the trace and the lower order terms. -/
theorem incompatible {g H p A : Fin n → ℝ} {B h W : ℝ}
    (ha : 0 < a) (hcoeff : ∀ i, A i ∈ Icc a b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hα : 0 < α) (hB : 0 < B)
    (hlarge : C + D + (n : ℝ) * b < α * (a * (1 - γ^2)))
    (hh : 0 ≤ h) (hhγ : h ≤ γ) (hγ : γ < 1)
    (hp : (∑ i, p i ^ 2) = 1 - h ^ 2)
    (hW : W ≤ B) (hg : ∀ i, g i = B * p i)
    (hH : ∀ i, B * (α * p i ^ 2 - h) ≤ H i)
    (hineq : (∑ i, A i * H i) ≤ C * Real.sqrt (∑ i, g i ^ 2) + D * W) : False := by
  have hgrad : Real.sqrt (∑ i, g i ^ 2) ≤ B := by
    refine Real.sqrt_le_iff.mpr ⟨hB.le, ?_⟩
    simp_rw [hg, mul_pow, ← Finset.mul_sum, hp]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg h))
  have hu : (∑ i, A i * H i) ≤ B * (C + D) := by
    refine hineq.trans ((add_le_add (mul_le_mul_of_nonneg_left hgrad hC)
      (mul_le_mul_of_nonneg_left hW hD)).trans_eq ?_)
    ring
  have hl (i) : B * (α * a * p i ^ 2 - b) ≤ A i * H i := by
    have hi := ha.trans_le (hcoeff i).1
    have h₁ := mul_le_mul_of_nonneg_right (hcoeff i).1 (mul_nonneg hα.le (sq_nonneg (p i)))
    have h₂ : A i * h ≤ b :=
      (mul_le_of_le_one_right hi.le (hhγ.trans hγ.le)).trans (hcoeff i).2
    calc
      _ ≤ B * (A i * (α * p i ^ 2 - h)) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        linarith
      _ = A i * (B * (α * p i ^ 2 - h)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hH i) hi.le
  have ht := (Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i).trans hu
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  have h₁ := le_of_mul_le_mul_left ht hB
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_left₀ hh hhγ 2) 1)
    (mul_nonneg hα.le ha.le)
  linarith

/-- A nonnegative supersolution cannot have both a zero and a positive
value on a connected sphere. -/
theorem strong_minimum_of_elliptic (hn : 0 < n) (hw : Continuous w)
    (h₀ : ∀ u, 0 ≤ w u) (hi : Inequality S k w 0)
    (ha : 0 < a)
    (hell : ∀ u i, fderiv ℝ (pk k) (S.radii u) (Pi.single i 1) ∈ Icc a b)
    (hz : ∃ u, w u = 0) : ∀ u, w u = 0 := by
  intro y
  by_contra hy
  obtain ⟨c, z, hz, hβ, hβ', hp⟩ :=
    tangent_cap hn hw h₀ hz ⟨y, (h₀ y).lt_of_ne (Ne.symm hy)⟩
  obtain ⟨γ, hγ, hγ'⟩ := exists_between hβ'
  obtain ⟨C, D, hC, hD, hineq⟩ := hi
  have hden : 0 < a * (1 - γ^2) := mul_pos ha (sub_pos.mpr (by
    nlinarith [hβ.trans hγ]))
  obtain ⟨α, hα'⟩ := exists_gt (max 1 ((C + D + (n : ℝ) * b) / (a * (1 - γ^2))))
  obtain ⟨hα₁, hα₂⟩ := max_lt_iff.mp hα'
  have hα := zero_lt_one.trans hα₁
  have hlarge := (div_lt_iff₀ hden).mp hα₂
  obtain ⟨δ, u, hδ, hlu, hhu, hle, hm⟩ := contact hw h₀ hz rfl hγ hγ' hp hα
  obtain ⟨e, v, ho, g, H, he, _, hd, hq⟩ := hineq u
  let B := δ * Real.exp (α * height c u) * α
  have hB : 0 < B := by unfold B; positivity
  have hwB : w u ≤ B := calc
    _ ≤ barrier c α (height c z) δ u := hle
    _ ≤ δ * Real.exp (α * height c u) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) hδ.le
    _ ≤ B := le_mul_of_one_le_right (by positivity) hα₁.le
  have hder (i) := derivatives hm (hd i)
  simp only [Pi.zero_apply, zero_add] at hq
  exact incompatible ha (hell u) hC hD hα hB hlarge (hβ.le.trans hlu) hhu.le hγ'
    (sum_height_sq c u e v he) hwB (fun i => (hder i).1) (fun i => (hder i).2) hq

end Barrier

/-- The strong minimum principle used in the proof of Guan–Ma, Theorem 1.2.
Weak convexity suffices for ellipticity because the prescribed pₖ is positive. -/
theorem strong_minimum (hk : 0 < k) : StrongMinimum n k := by
  intro S hs had j hj hi u hu
  have hkn : k ≤ n := by
    have h := (pos_iff hs k u).mp (had u k hk le_rfl)
    exact h.trans (by
      unfold WeakLimit.Support.rank
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => S.radii u i ≠ 0))
  obtain ⟨a, b, ha, hell⟩ := ellipticity hk hs had
  have hw : Continuous (σ S j) := (continuous_pk j).comp S.continuous_radii
  exact Barrier.strong_minimum_of_elliptic (hk.trans_le hkn) hw hj hi ha hell ⟨u, hu⟩

end ChristoffelMinkowski.GuanMa
