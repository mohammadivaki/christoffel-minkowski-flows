module

public import ChristoffelMinkowski.SphericalChain

/-!
# The cost of the Harnack chain

Only the number of steps and the constants in the local inequality
enter the estimate. The available time is independent of the two
directions.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ENNReal

namespace ChristoffelMinkowski.Parabolic

open TauCeti.PDE PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov

variable {m : ℕ} {l L U B D t s p C R r : ℝ} {w : E m → ℝ → ℝ}
    {x y : E m}

variable {i : ℕ}

def start (s d : ℝ) (i : ℕ) := s + 4 * (i:ℝ) * d

theorem start_succ (s d : ℝ) (i : ℕ) : start s d (i+1) = start s d i + 4*d := by
  simp only [start,Nat.cast_succ]; ring

theorem start_mono {i j : ℕ} (s : ℝ) {d : ℝ} (hd : 0 < d) (h : i ≤ j) :
    start s d i ≤ start s d j := by
  unfold start
  gcongr

def advances (m : ℕ) (L r C p : ℝ) (i : ℕ) :=
  (cost m L r C p / cellVolume m L r) ^ i

theorem advances_pos (hm : 0 < m) (hL : 0 < L) (hr : 0 < r)
    (hC : 0 < C) (p : ℝ) (i : ℕ) : 0 < advances m L r C p i :=
  pow_pos (div_pos (cost_pos hm hL hr hC p) (cellVolume_pos hm hL hr)) _

theorem Harnack.propagate (H : Harnack m l L B p C R) (hm : 0 < m) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (s : ℝ) (hc : Chain r x i y)
    (h : ∀ j ≤ i, ∀ z : E m, Band z →
      Super (parabolicCylinder m L z (start s (length m L r) j + 8 * length m L r) r) l L B 0 w) :
    moment (cell L x s r) p w ≤ advances m L r C p i *
      moment (cell L y (start s (length m L r) i) r) p w := by
  induction hc with
  | start hx => simp [advances,start]
  | @next i y z hc hz hd ih =>
    let d := length m L r
    have hu := h (i+1) le_rfl z hz
    have hi := integrableOn_rpow_parabolicBottomCylinder hm hL hr H.exponent.1 hu.smooth
    have hi' := hi.mono_set ((cell_subset L z (start s d (i+1)) hr).trans
      (ball_in_bottom L z _ hr))
    rw [start_succ] at hi' ⊢
    have ht := H.step hm hL hr hrR (start s d i) hd (h i (Nat.le_succ i) y hc.last) hi'
    apply (ih fun j hj => h j (Nat.le_succ_of_le hj)).trans
    unfold advances
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht (advances_pos hm hL hr H.constant p i).le

open Spherical Continuation

variable {n N : ℕ}

def span (N : ℕ) (d : ℝ) := (8 * (N:ℝ) + 8) * d

theorem span_eq (s d : ℝ) (N : ℕ) :
    s + span N d = start s d (N+N) + 8*d := by
  simp only [start,span,Nat.cast_add]; ring

theorem band_tube {x y : Ambient n} (hx : Band x) (h : dist y x ≤ 1/8) : y ∈ tube n := by
  rw [dist_eq_norm] at h
  have hh := abs_le.mp ((abs_norm_sub_norm_le y x).trans h)
  exact ⟨by linarith [hx.1,hh.1],by linarith [hx.2,hh.2]⟩

theorem Harnack.sphere (hn : 0 < n) (H : Harnack (n+1) l L B p C R) (hL : 0 < L)
    (hr : 0 < r) (hrR : r ≤ R) (hρ : 10 * √((n+1 : ℕ) : ℝ) * r ≤ 1/8)
    (hN : 0 < N) (hNr : 16 / (N:ℝ) ≤ r) (s : ℝ)
    {w : Ambient n → ℝ → ℝ}
    (h : Super (tube n ×ˢ Icc s (s+span N (length (n+1) L r))) l L B 0 w)
    (ht : t ∈ Icc (s+span N (length (n+1) L r)-4*length (n+1) L r)
      (s+span N (length (n+1) L r))) (u v : Directions n) :
    moment (cell L u.val s r) p w ≤
      advances (n+1) L r C p (N+N) * cost (n+1) L r C p * (w v.val t) ^ p := by
  let d := length (n+1) L r
  have hm := Nat.succ_pos n
  have hd : 0 < d := length_pos hm hL hr
  have hh (j) (hj : j ≤ N+N) (z : Ambient n) (hz : Band z) :
      Super (parabolicCylinder (n+1) L z (start s d j + 8*d) r) l L B 0 w := by
    apply h.mono
    intro q hq
    rw [mem_parabolicCylinder] at hq
    refine ⟨band_tube hz ((mem_closedBall.mp hq.1).trans hρ),?_,?_⟩
    · have h₀ : s ≤ start s d j := by unfold start; exact le_add_of_nonneg_right (by positivity)
      have hd' : d = parabolicTimeScale (n+1) L * r ^ 2 := rfl
      linarith only [hq.2.1,h₀,hd']
    · rw [span_eq]
      exact hq.2.2.trans (add_le_add_left (start_mono s hd hj) _)
  have hc := chain_sphere hn hN hNr u v
  apply (H.propagate hm hL hr hrR s hc hh).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (advances_pos hm hL hr H.constant p _).le
  apply H.cell_le hm hL hr hrR _ (hh _ le_rfl _ hc.last) (mem_closedBall_self (by positivity))
  rw [span_eq] at ht
  exact ⟨by linarith [ht.1],ht.2⟩

end ChristoffelMinkowski.Parabolic
