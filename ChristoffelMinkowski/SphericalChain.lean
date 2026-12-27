module

public import ChristoffelMinkowski.ParabolicChain

/-!
# Harnack chains on the unit sphere

The two chords joining the endpoints to a common perpendicular
direction stay inside the annulus. Each chord is divided into N
pieces of equal length.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x y : E m}

def Band (x : E m) := (2:ℝ) / 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 1

inductive Chain (r : ℝ) (x : E m) : ℕ → E m → Prop
  | start : Band x → Chain r x 0 x
  | next {i y z} : Chain r x i y → Band z → dist z y ≤ r / 8 → Chain r x (i+1) z

variable {i j N n : ℕ} {z : E m}

theorem Chain.last (h : Chain r x i y) : Band y := by
  cases h with
  | start hx => exact hx
  | next _ hy _ => exact hy

theorem Chain.append (h : Chain r x i y) (k : Chain r y j z) : Chain r x (i+j) z := by
  induction k with
  | start _ => exact h
  | next _ hz hd ih => exact ih.next hz hd

theorem band_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 ≤ ⟪x,y⟫)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : Band ((1-a) • x + a • y) := by
  have ha' := sub_nonneg.mpr ha.2
  have hn : ‖(1-a) • x‖ = 1-a := by rw [norm_smul,hx,mul_one,Real.norm_of_nonneg ha']
  have hn' : ‖a • y‖ = a := by rw [norm_smul,hy,mul_one,Real.norm_of_nonneg ha.1]
  refine ⟨?_,by linarith [norm_add_le ((1-a) • x) (a • y)]⟩
  have hsq := norm_add_sq_real ((1-a) • x) (a • y)
  rw [hn,hn',real_inner_smul_left,real_inner_smul_right] at hsq
  nlinarith [mul_nonneg ha' (mul_nonneg ha.1 h),sq_nonneg (2*a-1),
    norm_nonneg ((1-a) • x + a • y)]

theorem chain_chord (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : 0 ≤ ⟪x,y⟫)
    (hN : 0 < N) (hr : 16 / (N:ℝ) ≤ r) : Chain r x N y := by
  let c (i : ℕ) := (1-(i:ℝ)/N) • x + ((i:ℝ)/N) • y
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hc (i : ℕ) (hi : i ≤ N) : Band (c i) :=
    band_chord hx hy h ⟨by positivity, (div_le_one hn).mpr (by exact_mod_cast hi)⟩
  have hd (i : ℕ) : dist (c (i+1)) (c i) ≤ r/8 := by
    have he : c (i+1) - c i = ((N:ℝ)⁻¹) • (y-x) := by
      unfold c
      push_cast
      simp only [div_eq_mul_inv,add_mul,one_mul,sub_smul,add_smul,smul_sub]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hb : ‖y-x‖ ≤ 2 := by linarith [norm_sub_le y x]
    have := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hn.le)
    rw [div_eq_mul_inv] at hr
    linarith
  have hh (i : ℕ) (hi : i ≤ N) : Chain r x i (c i) := by
    induction i with
    | zero =>
      have : c 0 = x := by simp [c]
      rw [this]
      exact Chain.start (by simp [Band,hx]; norm_num)
    | succ i ih => exact (ih (Nat.le_of_succ_le hi)).next (hc _ hi) (hd i)
  simpa [c,hn.ne'] using hh N le_rfl

open Spherical

theorem chain_sphere (hn : 0 < n) (hN : 0 < N) (hr : 16 / (N:ℝ) ≤ r)
    (u v : Directions n) : Chain r u.val (N+N) v.val := by
  obtain ⟨_,e,_⟩ := principal_constant u zero_lt_one
  let w := (e ⟨0,hn⟩).val
  have hw : ‖w‖ = 1 := e.norm_eq_one _
  have hu : ⟪u.val,w⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e ⟨0,hn⟩).prop
  obtain ⟨z,hz,h₁,h₂⟩ : ∃ z : Ambient n, ‖z‖ = 1 ∧ 0 ≤ ⟪u.val,z⟫ ∧ 0 ≤ ⟪z,v.val⟫ := by
    rcases le_total 0 ⟪w,v.val⟫ with h | h
    · exact ⟨w,hw,hu.ge,h⟩
    · exact ⟨-w,by rwa [norm_neg],by rw [inner_neg_right,hu,neg_zero],
        by rw [inner_neg_left]; exact neg_nonneg.mpr h⟩
  exact (chain_chord (norm_eq_of_mem_sphere u) hz h₁ hN hr).append
    (chain_chord hz (norm_eq_of_mem_sphere v) h₂ hN hr)

end ChristoffelMinkowski.Parabolic
