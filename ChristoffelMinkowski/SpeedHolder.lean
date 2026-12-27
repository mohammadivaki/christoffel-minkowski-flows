module

public import ChristoffelMinkowski.ParabolicInterior

/-!
# Lemma 6.1 away from the initial slice of the graph

The Hölder exponent for F is independent of the time reserved for
interior estimates. The constant may depend on this time.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open Spherical TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov
open Continuation Continuation.Radial

variable {n k : ℕ} {l L U B D t s a T α ρ ε : ℝ} {w : Ambient n → ℝ → ℝ}
    {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n} {I : Set ℝ}

theorem sphere_room (n : ℕ) (hL : 0 < L) (hε : 0 < ε) :
    ∃ ρ > 0, ∀ {a T : ℝ}, ∀ z ∈ sphere (0 : Ambient n) 1 ×ˢ Ico (a+ε) T,
      Room (tube n ×ˢ Ioo a T) L ρ z := by
  let A := 10 * √((n+1 : ℕ) : ℝ)
  let H := 8 * parabolicTimeScale (n+1) L
  have ha : 0 < A := by unfold A; positivity
  have hh : 0 < H := mul_pos (by norm_num) (parabolicTimeScale_pos (Nat.succ_pos n) hL)
  let ρ := min (1/4 / A) (√(ε / (2 * H)))
  have hp : 0 < ρ := lt_min (by positivity) (by positivity)
  refine ⟨ρ,hp,?_⟩
  rintro a T ⟨x,t⟩ ⟨hx,ht⟩ r ⟨hr,hr'⟩ ⟨y,s⟩ h
  rw [mem_parabolicCylinder] at h
  have h₁ : A * r ≤ 1 / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp (hr'.trans (min_le_left _ _))
  have h₂ : H * r ^ 2 ≤ ε / 2 := by
    have hu := pow_le_pow_left₀ hr.le (hr'.trans (min_le_right _ _)) 2
    rw [Real.sq_sqrt (by positivity)] at hu
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * H)).mp hu]
  have hx' : ‖x‖ = 1 := by simpa using hx
  have he : |‖y‖ - ‖x‖| ≤ 1 / 4 :=
    (abs_norm_sub_norm_le y x).trans (by rw [← dist_eq_norm]; exact (mem_closedBall.mp h.1).trans h₁)
  have ht' : t - H * r ^ 2 ≤ s := h.2.1
  refine ⟨⟨?_,?_⟩,?_,h.2.2.trans_lt ht.2⟩
  · linarith [(abs_le.mp he).1]
  · linarith [(abs_le.mp he).2]
  · linarith [ht.1]

theorem sphere_holder (h : Holder (sphere (0 : Ambient n) 1 ×ˢ I) α B w)
    {f : ℝ → Directions n → ℝ} (hf : ∀ t ∈ I, ∀ y, f t y = w y.val t) :
    Continuation.Parabolic I α B f := by
  constructor
  · intro t ht x y
    rw [hf t ht,hf t ht,Real.dist_eq]
    have he := h (x.val,t) ⟨x.prop,ht⟩ (y.val,t) ⟨y.prop,ht⟩
    simpa only [parabolicDist_def,sub_self,abs_zero,Real.sqrt_zero,add_zero,← dist_eq_norm] using! he
  · intro t ht s hs x
    rw [hf t ht,hf s hs,Real.dist_eq]
    have he := h (x.val,t) ⟨x.prop,ht⟩ (x.val,s) ⟨x.prop,hs⟩
    simp only [parabolicDist_def,sub_self,norm_zero,zero_add,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (abs_nonneg _),show (1:ℝ) / 2 * α = α / 2 by ring] at he
    exact he

theorem sphere_estimate (n : ℕ) (hl : 0 < l) (hL : l ≤ L)
    (B : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧
    ∀ {a T : ℝ} {w : Ambient n → ℝ → ℝ},
      Equation (tube n ×ˢ Ioo a T) l L B D U w →
      Holder (sphere (0 : Ambient n) 1 ×ˢ Ico (a+ε) T) α K w := by
  have hm := Nat.succ_pos n
  obtain ⟨p,C,R,H⟩ := harnack hm hl hL B
  obtain ⟨α,hα,hgap⟩ := small_exponent (parabolicShrinkFactor_pos hm) (contraction_mem p C).2
  refine ⟨α,hα,fun ε hε => ?_⟩
  obtain ⟨ρ,hρ,hr⟩ := sphere_room n (hl.trans_le hL) hε
  obtain ⟨K,hK,hi⟩ := H.interior hm (hl.trans_le hL) hD hU hρ hα hgap
  exact ⟨K,hK,fun {_ _ _} he => hi he
    (Set.prod_mono (tube_sphere n) fun _ ht => ⟨(lt_add_of_pos_right _ hε).trans_le ht.1,ht.2⟩)
    hr⟩

theorem speed_estimate (n : ℕ) (hl : 0 < l) (hL : 0 < L)
    (B : ℝ) (hD : 0 ≤ D) (hU : 0 ≤ U) :
    ∃ α ∈ Ioo (0:ℝ) 1, ∀ ε > 0, ∃ K : ℝ, 0 ≤ K ∧
      ∀ {a T : ℝ} {k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ}
        {z : Ambient n} {I : Set ℝ},
      k ≤ n → (∀ t ∈ Ioo a T, SolvesAt k φ W t) →
      (∀ t ∈ Ioo a T, Regular W z t) →
      (∀ t ∈ Ioo a T, ∀ y, speedF k W t y ≤ U) →
      ∀ hI : ∀ t ∈ I, Regular W z t,
      LinearEquation (Ioo a T) l L B D ((graph hI).F k) →
      Continuation.Parabolic (Ico (a+ε) T) α K ((graph hI).F k) := by
  obtain ⟨α,hα,h⟩ := sphere_estimate n (lt_min (by positivity : 0 < l / 4) zero_lt_one)
    ((min_le_right _ _).trans (le_max_right (L * 4) _)) ((n:ℝ) * (B * 2))
    (show 0 ≤ D * U + D by positivity) hU
  refine ⟨α,hα,fun ε hε => ?_⟩
  obtain ⟨K,hK,hh⟩ := h ε hε
  refine ⟨K,hK,?_⟩
  intro a T k W φ z I hkn hw hr hu hI he
  have hw' (t) (ht : t ∈ Ioo a T) : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hw s hs
  have hp := speed_equation hkn hl hL hw' hr hI hu he
  apply sphere_holder (hh hp)
  intro t ht y
  have ht' : t ∈ Ioo a T := ⟨(lt_add_of_pos_right _ hε).trans_le ht.1,ht.2⟩
  exact (Speed.value hkn (hw _ ht') (hr _ ht') y).symm

end ChristoffelMinkowski.Parabolic
