module

public import ChristoffelMinkowski.Quotient
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The scalar tests at the first null eigenvector in Proposition 3.1

Along a principal geodesic write the Weingarten operator in a parallel
orthonormal frame. Test the pinching tensor on a vector whose components
are eᵢ − r γ. The second derivative at zero gives the correction term in
(3.1). For the time derivative we keep a coordinate vector fixed on the
parameter manifold and differentiate its evolving metric.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Finset
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Pinching

open Evolution

variable {n k : ℕ} {X : Type*} {A : ℝ → X → Frame n} {t T ε : ℝ} {x : X} {i : Fin n}

/-- The value and the first two derivatives at zero of a scalar function. -/
def Jet (f : ℝ → ℝ) (x v a : ℝ) : Prop :=
  f 0 = x ∧ ∃ d : ℝ → ℝ, d 0 = v ∧ (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f (d r) r) ∧
    HasDerivAt d a 0

namespace Jet

variable {f g : ℝ → ℝ} {x v a y w b : ℝ}

theorem sub (h : Jet f x v a) (h' : Jet g y w b) :
    Jet (fun r => f r - g r) (x-y) (v-w) (a-b) := by
  obtain ⟨hf, d, hd, he, hj⟩ := h
  obtain ⟨hg, D, hD, hE, hJ⟩ := h'
  refine ⟨by simp only [hf, hg], d - D, by rw [Pi.sub_apply, hd, hD], ?_, hj.sub hJ⟩
  filter_upwards [he, hE] with r hr hR
  exact hr.sub hR

theorem add (h : Jet f x v a) (h' : Jet g y w b) :
    Jet (fun r => f r + g r) (x+y) (v+w) (a+b) := by
  obtain ⟨hf, d, hd, he, hj⟩ := h
  obtain ⟨hg, D, hD, hE, hJ⟩ := h'
  refine ⟨by simp only [hf, hg], d + D, by rw [Pi.add_apply, hd, hD], ?_, hj.add hJ⟩
  filter_upwards [he, hE] with r hr hR
  exact hr.add hR

theorem mul (h : Jet f x v a) (h' : Jet g y w b) :
    Jet (fun r => f r * g r) (x*y) (v*y+x*w) (a*y+2*v*w+x*b) := by
  obtain ⟨hf, d, hd, he, hj⟩ := h
  obtain ⟨hg, D, hD, hE, hJ⟩ := h'
  refine ⟨by simp only [hf, hg], fun r => d r * g r + f r * D r, by simp only [hd, hg, hf, hD], ?_, ?_⟩
  · filter_upwards [he, hE] with r hr hR
    exact hr.mul hR
  · apply ((hj.mul hE.self_of_nhds).add (he.self_of_nhds.mul hJ)).congr_deriv
    rw [hd, hg, hf, hD]
    ring

theorem scale (c : ℝ) (h : Jet f x v a) :
    Jet (fun r => c * f r) (c*x) (c*v) (c*a) := by
  obtain ⟨hf, d, hd, he, hj⟩ := h
  refine ⟨by simp only [hf], fun r => c * d r, by simp only [hd], ?_, hj.const_mul c⟩
  filter_upwards [he] with r hr
  exact hr.const_mul c

theorem sum {f : Fin n → ℝ → ℝ} {x v a : Fin n → ℝ}
    (h : ∀ i, Jet (f i) (x i) (v i) (a i)) :
    Jet (fun r => ∑ i, f i r) (∑ i, x i) (∑ i, v i) (∑ i, a i) := by
  choose d hd he hj using fun i => (h i).2
  refine ⟨sum_congr rfl fun i _ => (h i).1, fun r => ∑ i, d i r,
    sum_congr rfl fun i _ => hd i, ?_, HasDerivAt.fun_sum fun i _ => hj i⟩
  filter_upwards [eventually_all.mpr he] with r hr
  exact HasDerivAt.fun_sum fun i _ => hr i

theorem ident : Jet (fun r => r) 0 1 0 :=
  ⟨rfl, fun _ => 1, rfl, Eventually.of_forall hasDerivAt_id', hasDerivAt_const _ _⟩

theorem minimum (h : Jet f 0 v a) (hm : ∀ r, 0 ≤ f r) : v = 0 ∧ 0 ≤ a := by
  obtain ⟨hf, d, rfl, he, hj⟩ := h
  have hh : ∀ r, f 0 ≤ f r := fun r => hf.trans_le (hm r)
  have hl : IsLocalMin f 0 := Eventually.of_forall hh
  exact ⟨hl.hasDerivAt_eq_zero he.self_of_nhds, WeakLimit.second_nonneg hh he hj⟩

end Jet

/-- Components of the second fundamental form in an orthonormal frame,
given by the change of basis to the principal directions. -/
def Spectral (P : Frame n) (M : Entries n) : Prop :=
  ∃ R : Entries n, (∀ a b, ∑ j, R j a * R j b = if a = b then 1 else 0) ∧
    (∀ j, ∑ a, R j a * R j a = 1) ∧ ∀ a b, M a b = ∑ j, P.κ j * R j a * R j b

def pinched (ε : ℝ) (M : Entries n) (p q : Fin n) :=
  M p q - if p = q then ε * (∑ j, M j j) else 0

theorem Spectral.pinched_eq {P : Frame n} {M : Entries n} (hs : Spectral P M) (ε : ℝ) :
    ∃ R : Entries n, ∀ a b, pinched ε M a b = ∑ j, P.S ε j * R j a * R j b := by
  obtain ⟨R, hc, hr, hR⟩ := hs
  have ht : ∑ a, M a a = P.H := by
    simp only [hR, mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum, hr, mul_one, Frame.H]
  refine ⟨R, fun a b => ?_⟩
  rw [pinched, ht]
  simp only [hR, Frame.S, sub_mul, sum_sub_distrib]
  congr 1
  simp only [mul_assoc, ← mul_sum, hc, mul_ite, mul_one, mul_zero]

/-- Evaluation on the vector with components eᵢ − r γ. -/
def test (S : Entries n) (i : Fin n) (γ : Fin n → ℝ) (r : ℝ) :=
  S i i - 2 * r * (∑ p, γ p * S i p) + (r * r) * (∑ p, ∑ q, γ p * γ q * S p q)

theorem test_nonneg {M R : Entries n} {v : Fin n → ℝ}
    (hR : ∀ a b, M a b = ∑ j, v j * R j a * R j b)
    (hp : ∀ j, 0 ≤ v j) (i : Fin n) (γ : Fin n → ℝ) (r : ℝ) :
    0 ≤ test M i γ r := by
  have h₁ : ∑ p, γ p * M i p =
      ∑ j, v j * R j i * (∑ p, γ p * R j p) := by
    simp only [hR, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun p _ => by ring
  have h₂ : (∑ p, ∑ q, γ p * γ q * M p q) =
      ∑ j, v j * (∑ p, γ p * R j p) ^ 2 := by
    simp only [hR, mul_sum]
    simp_rw [sum_comm (f := fun q j => γ _ * γ q * (v j * R j _ * R j q))]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sq, sum_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun q _ => by ring
  rw [test, h₁, h₂, hR, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_nonneg fun j _ => ?_
  convert mul_nonneg (hp j) (sq_nonneg (R j i - r * (∑ p, γ p * R j p))) using 1
  ring

theorem Spectral.test_nonneg {P : Frame n} {M : Entries n} (hs : Spectral P M)
    (hp : ∀ j, 0 ≤ P.S ε j) (i : Fin n) (γ : Fin n → ℝ) (r : ℝ) :
    0 ≤ test (pinched ε M) i γ r := by
  obtain ⟨R, hR⟩ := hs.pinched_eq ε
  exact Pinching.test_nonneg hR hp i γ r

/-- The Weingarten matrix along the geodesic in the direction l. The
matrix U a is its covariant derivative in direction a. All components
are taken in a parallel orthonormal frame. -/
structure SpatialCurve (A : ℝ → X → Frame n) (t : ℝ) (x : X)
    (C : Covariant (A t x)) (l : Fin n) where
  c : ℝ → X
  center : c 0 = x
  W : ℝ → Entries n
  U : Fin n → ℝ → Entries n
  spectral : ∀ r, Spectral (A t (c r)) (W r)
  principal : W 0 = h (A t x)
  differential : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt W (U l r) r
  gradient : ∀ a, U a 0 = fun p q => (A t x).T p q a
  hessian : ∀ a, HasDerivAt (U a) (fun p q => C.d₂ p q a l) 0

namespace SpatialCurve

variable {C : Covariant (A t x)} {l : Fin n} (G : SpatialCurve A t x C l)
include G

private theorem component (p q : Fin n) :
    Jet (fun r => G.W r p q) (h (A t x) p q) ((A t x).T p q l) (C.d₂ p q l l) := by
  refine ⟨by simp only [G.principal], fun r => G.U l r p q, by simp only [G.gradient], ?_, ?_⟩
  · filter_upwards [G.differential] with r hr
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hr p) q
  · exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (G.hessian l) p) q

private theorem entry (ε : ℝ) (p q : Fin n) :
    Jet (fun r => pinched ε (G.W r) p q) (if p = q then (A t x).S ε p else 0)
      ((A t x).T p q l - if p = q then ε * (∑ j, (A t x).T j j l) else 0)
      (C.d₂ p q l l - if p = q then ε * (∑ j, C.d₂ j j l l) else 0) := by
  by_cases hp : p = q
  · subst q
    simpa only [pinched, h, Frame.S, Frame.H, ite_true] using
      (G.component p p).sub (Jet.scale ε (Jet.sum fun j => G.component j j))
  · simpa only [pinched, h, hp, ite_false, sub_zero] using G.component p q

/-- At first contact the unperturbed vector has vanishing spatial derivative.
The affine variation of that vector gives the full inequality for arbitrary γ. -/
theorem first_null (hn : FirstNull A ε t x i) (γ : Fin n → ℝ) :
    (A t x).T i i l = ε * (∑ j, (A t x).T j j l) ∧
    2 * (∑ p, (2 * γ p * ((A t x).T i p l -
      if i = p then ε * (∑ j, (A t x).T j j l) else 0) - (γ p)^2 * (A t x).S ε p)) ≤
      C.d₂ i i l l - ε * (∑ j, C.d₂ j j l l) := by
  have hm (r : ℝ) : 0 ≤ test (pinched ε (G.W r)) i γ r :=
    (G.spectral r).test_nonneg (hn.2.1 (G.c r)) i γ r
  have h₁ := Jet.sum fun p => Jet.scale (γ p) (G.entry ε i p)
  have h₂ := Jet.sum fun p => Jet.sum fun q => Jet.scale (γ p * γ q) (G.entry ε p q)
  have h₀ := ((G.entry ε i i).sub ((Jet.ident.scale 2).mul h₁)).add
    ((Jet.ident.mul Jet.ident).mul h₂)
  simp only [ite_true, hn.1, mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add,
    mul_ite, sum_ite_eq, Finset.mem_univ] at h₀
  obtain ⟨hgrad, htest⟩ := h₀.minimum hm
  refine ⟨sub_eq_zero.mp hgrad, ?_⟩
  rw [sum_sub_distrib]
  simp_rw [sq, mul_assoc, ← mul_sum] at htest ⊢
  linarith only [htest]

end SpatialCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At fixed parameter x, e is the coordinate frame and W the mixed
Weingarten tensor. The two sums of squares give the metric and the
second fundamental form in terms of principal coordinates. -/
structure TemporalCurve (A : ℝ → X → Frame n) (t : ℝ) (x : X)
    (N : Normal (A t x) E) where
  e : ℝ → Fin n → E
  W : ℝ → Entries n
  dt : Entries n
  initial : e t = N.e
  principal : W t = h (A t x)
  differential : ∀ i j, HasDerivAt (fun s => W s i j) (dt i j) t
  velocity : ∀ i, HasDerivAt (fun s => e s i)
    (N.gradSpeed i • N.ν + ((A t x).μ * (A t x).f - (A t x).F) • N.dν i) t
  spectral : ∀ᶠ s in 𝓝 t, (∑ j, W s j j) = (A s x).H ∧ ∀ i, ∃ v : Fin n → ℝ,
    ⟪e s i, e s i⟫ = ∑ j, (v j)^2 ∧
    (∑ j, W s i j * ⟪e s i,e s j⟫) = ∑ j, (A s x).κ j * (v j)^2

namespace TemporalCurve

variable {N : Normal (A t x) E} (G : TemporalCurve A t x N)

def value (ε : ℝ) (i : Fin n) (s : ℝ) :=
  (∑ j, G.W s i j * ⟪G.e s i,G.e s j⟫) - ε * (∑ j, G.W s j j) * ⟪G.e s i,G.e s i⟫

theorem at_time (ε : ℝ) (i : Fin n) :
    G.value ε i t = (A t x).S ε i := by
  simp only [value, G.principal, G.initial, N.orthogonal, h, ite_true, mul_ite, mul_zero,
    mul_one, sum_ite_eq, Finset.mem_univ, Frame.S, Frame.H]

theorem derivative (ε : ℝ) (i : Fin n) :
    HasDerivAt (G.value ε i) (G.dt i i +
      2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i * (A t x).κ i -
      ε * (∑ j, G.dt j j) -
      ε * (A t x).H * (2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i)) t := by
  have hm := N.metric G.initial G.velocity
  have h₁ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (G.differential i j).mul (hm i j)
  have h₂ := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => G.differential j j
  apply (h₁.sub ((h₂.const_mul ε).mul (hm i i))).congr_deriv
  simp only [G.initial, N.orthogonal, G.principal, h, ite_true, mul_ite, mul_zero, mul_one,
    sum_add_distrib, sum_ite_eq, Finset.mem_univ, Frame.H]
  ring

theorem first_null (ht : 0 < t) (hn : FirstNull A ε t x i) :
    G.dt i i + 2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i * (A t x).κ i -
      ε * (∑ j, G.dt j j) -
      ε * (A t x).H * (2 * ((A t x).μ * (A t x).f - (A t x).F) * (A t x).κ i) ≤ 0 := by
  apply le_of_tendsto ((G.derivative ε i).tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [Ico_mem_nhdsLT ht, G.spectral.filter_mono nhdsWithin_le_nhds] with s hs hh
  rw [slope_def_field, G.at_time, hn.1, sub_zero]
  apply div_nonpos_of_nonneg_of_nonpos _ (sub_nonpos.mpr hs.2.le)
  obtain ⟨v, h₁, h₂⟩ := hh.2 i
  rw [value, hh.1, h₁, h₂, mul_sum, ← sum_sub_distrib]
  exact sum_nonneg fun j _ => by
    rw [← sub_mul]
    exact mul_nonneg (hn.2.2 s hs x j).le (sq_nonneg _)

end TemporalCurve

/-- The angular correction is obtained before taking any supremum over Γ. -/
theorem first_null_test {N : Normal (A t x) E} {C : Covariant (A t x)}
    (G : TemporalCurve A t x N) (D : ∀ l, SpatialCurve A t x C l)
    (hell : ∀ l, 0 ≤ (A t x).dF l) (ht : 0 < t) (hn : FirstNull A ε t x i) :
    (∀ m, (A t x).T i i m = ε * (∑ j, (A t x).T j j m)) ∧ ∀ Γ,
      pinchingL C G.dt ε i + 2 * (A t x).correction ε i Γ ≤ 0 := by
  refine ⟨fun m => ((D m).first_null hn 0).1, fun Γ => ?_⟩
  have hsum : 2 * (A t x).correction ε i Γ ≤ ∑ l, (A t x).dF l *
      (C.d₂ i i l l - ε * ∑ j, C.d₂ j j l l) := by
    rw [Frame.correction, mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((D l).first_null hn (Γ l)).2 (hell l)
  rw [pinchingL, L]
  linarith only [hsum, G.first_null ht hn]

def diagonalMatrix (v : Fin n → ℝ) : Entries n := fun i j => if i = j then v i else 0

theorem spectral_diagonal (P : Frame n) : Spectral P (diagonalMatrix P.κ) := by
  refine ⟨fun i j => if i = j then 1 else 0, ?_, ?_, ?_⟩
  · intro a b
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]
  · intro j
    simp
  · intro a b
    simp [diagonalMatrix, mul_ite]
    by_cases h : a = b
    · simp [h]
    · simp [h, Ne.symm h]

/-- The diagonal differential of the matrix speed is determined by its
restriction to diagonal Weingarten matrices. -/
theorem speed_differential {P : Frame n} {F : Entries n → ℝ}
    (S : SpeedDerivatives P F) (hF : ∀ v, F (diagonalMatrix v) = curvatureSpeed k v)
    (hp : ∀ j, 0 < P.κ j) (i : Fin n) :
    P.dF i = fderiv ℝ (curvatureSpeed k) P.κ (Pi.single i 1) := by
  let v : Fin n → ℝ := Pi.single i 1
  have he (r : ℝ) : h P + r • diagonalMatrix v = diagonalMatrix (P.κ + r • v) := by
    funext j l
    by_cases hj : j = l <;> simp [h, diagonalMatrix, hj]
  have hd : HasDerivAt (fun r : ℝ => F (h P + r • diagonalMatrix v))
      (S.D (diagonalMatrix v)) 0 := S.first.hasLineDerivAt _
  simp_rw [he, hF] at hd
  have ha : HasDerivAt (fun r : ℝ => curvatureSpeed k (P.κ + r • v))
      (fderiv ℝ (curvatureSpeed k) P.κ v) 0 :=
    (differentiableAt_curvatureSpeed k hp).hasFDerivAt.hasLineDerivAt _
  simpa [S.diagonal, diagonalMatrix, v, Pi.single_apply, mul_ite] using hd.unique ha

variable {C : Covariant (A t x)}

/-- Hessian of the matrix speed in a frame parallel along each geodesic. -/
def secondSpeed (F : Entries n → ℝ) (D : ∀ j, SpatialCurve A t x C j) (i j : Fin n) :=
  deriv (fun r => fderiv ℝ F ((D j).W r) ((D j).U i r)) 0

def normalField (D : ∀ j, SpatialCurve A t x C j) (e : Fin n → ℝ → Fin n → E)
    (i j : Fin n) (r : ℝ) : E := ∑ m, (D j).W r i m • e j r m

/-- Hessian of f composed with the normal, using the Weingarten equation. -/
def secondAnisotropy (f : E → ℝ) (ν : X → E)
    (D : ∀ j, SpatialCurve A t x C j) (e : Fin n → ℝ → Fin n → E) (i j : Fin n) :=
  deriv (fun r => fderiv ℝ f (ν ((D j).c r)) (normalField D e i j r)) 0

/-- The local differentiations of the embedding and its normal in §2.
The last identity commutes time and space derivatives of the normal.
These data are independent of the pinching constant and of the choice
of null vector. -/
structure Coordinates (k : ℕ) (A : ℝ → X → Frame n) (t : ℝ) (x : X)
    (f : E → ℝ) (z ν : X → E) where
  N : Normal (A t x) E
  C : Covariant (A t x)
  F : Entries n → ℝ
  S : SpeedDerivatives (A t x) F
  speed : (A t x).F = F (h (A t x))
  spectral : ∀ (P : Frame n) (M : Entries n), Spectral P M → F M = curvatureSpeed k P.κ
  normal : ν x = N.ν
  value : (A t x).f = f N.ν
  gradient : fderiv ℝ f N.ν = N.g
  hessian : fderiv ℝ (fderiv ℝ f) N.ν = N.Q
  D : ∀ j, SpatialCurve A t x C j
  e : Fin n → ℝ → Fin n → E
  initial : ∀ j, e j 0 = N.e
  tangent : ∀ j, HasDerivAt (fun r => z ((D j).c r)) (N.e j) 0
  weingarten : ∀ j, HasDerivAt (fun r => ν ((D j).c r)) (N.dν j) 0
  gauss : ∀ j m, HasDerivAt (fun r => e j r m) ((-h (A t x) m j) • N.ν) 0
  G : TemporalCurve A t x N
  commute : ∀ i, HasDerivAt (fun r => ∑ j, G.W r i j • G.e r j)
    (((A t x).κ i * N.gradSpeed i) • N.ν -
      ∑ j, ((A t x).μ * secondAnisotropy f ν D e i j - secondSpeed F D i j) • N.e j) t

open scoped ContDiff
namespace Coordinates

variable {f : E → ℝ} {z ν : X → E} (P : Coordinates k A t x f z ν)

theorem diagonal (v : Fin n → ℝ) : P.F (diagonalMatrix v) = curvatureSpeed k v :=
  P.spectral { A t x with κ := v } _ (spectral_diagonal _)

theorem spatial (j : Fin n) :
    HasDerivAt (P.D j).W (fun a b => (A t x).T a b j) 0 := by
  rw [← (P.D j).gradient j]
  exact (P.D j).differential.self_of_nhds

theorem speed_hessian (i j : Fin n) : secondSpeed P.F P.D i j =
    (∑ l, (A t x).dF l * P.C.d₂ l l i j) + quadratic (A t x) i j := by
  refine P.S.hessian P.C (W := fun j => (P.D j).W) (U := fun i j => (P.D j).U i)
    (fun j => (P.D j).principal) (fun i j => (P.D j).gradient i) P.spatial
    (fun i j => (P.D j).hessian i) (fun i j => ?_) i j
  have hd : HasFDerivAt (fderiv ℝ P.F) P.S.D₂ ((P.D j).W 0) := by
    rw [(P.D j).principal]
    exact P.S.second
  exact ((hd.comp_hasDerivAt 0 (P.spatial j)).clm_apply
    ((P.D j).hessian i)).differentiableAt.hasDerivAt

theorem normal_value (i j : Fin n) : normalField P.D P.e i j 0 = P.N.dν i := by
  simp only [normalField, (P.D j).principal, P.initial, h, ite_smul, zero_smul, sum_ite_eq,
    Finset.mem_univ, ite_true, Normal.dν]

theorem normal_derivative (i j : Fin n) :
    HasDerivAt (normalField P.D P.e i j) (P.N.d₂ν i j) 0 :=
  P.N.normal_second i j (P.initial j) (P.D j).principal (P.gauss j)
    (fun m => hasDerivAt_pi.mp (hasDerivAt_pi.mp (P.spatial j) i) m)

set_option maxHeartbeats 600000 in
theorem anisotropy_hessian (hf : ContDiffAt ℝ ∞ f (ν x)) :
    P.N.HessianRule (secondAnisotropy f ν P.D P.e) := by
  rw [P.normal] at hf
  have hQ : HasFDerivAt (fderiv ℝ f) P.N.Q P.N.ν := by
    rw [← P.hessian]
    exact ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs (a b) : P.N.Q a b = P.N.Q b a := by
    rw [← P.hessian]
    exact hf.isSymmSndFDerivAt (by simp) a b
  intro i j
  have hn : ν ((P.D j).c 0) = P.N.ν := by rw [(P.D j).center, P.normal]
  have hd : HasFDerivAt (fderiv ℝ f) P.N.Q (ν ((P.D j).c 0)) := by rw [hn]; exact hQ
  have h := (hd.comp_hasDerivAt 0 (P.weingarten j)).clm_apply (P.normal_derivative i j)
  change deriv (fun r => (fderiv ℝ f ∘ (fun r => ν ((P.D j).c r))) r
    (normalField P.D P.e i j r)) 0 = _
  rw [h.deriv, P.normal_value, Function.comp_apply, hn, P.gradient, hs (P.N.dν j) (P.N.dν i)]

theorem variation :
    Variation (A t x) P.G.dt (secondSpeed P.F P.D) (secondAnisotropy f ν P.D P.e) :=
  P.N.variation P.G.initial P.G.principal P.G.velocity P.G.differential P.commute

end Coordinates

/-- Andrews' first-contact test, using the evolution computed in Lemma 2.1. -/
theorem tensor_maximum {f : E → ℝ} {z ν : ℝ → X → E}
    (hk : 0 < k) (hkn : k ≤ n)
    (hκ : ∀ t ∈ Ioo 0 T, ∀ x j, 0 < (A t x).κ j)
    (hf : ∀ t ∈ Ioo 0 T, ∀ x, ContDiffAt ℝ ∞ f (ν t x))
    (hc : ∀ t ∈ Ioo 0 T, ∀ x, Nonempty (Coordinates k A t x f (z t) (ν t))) :
    TensorMaximumPrinciple A T := by
  apply Evolution.tensorMaximumPrinciple (E := E)
  intro ε _ t ht x i hi
  obtain ⟨P⟩ := hc t ht x
  have hd := speed_differential P.S P.diagonal (hκ t ht x)
  have he := euler_of_curvatureSpeed (A t x) hk hkn (hκ t ht x)
    (P.speed.trans (P.diagonal _)) hd
  exact ⟨P.C, P.N, P.G.dt, _, _, he, P.variation, P.speed_hessian,
    P.anisotropy_hessian (hf t ht x),
    first_null_test P.G P.D (Curvature.elliptic_diagonal hkn (hκ t ht x) hd) ht.1 hi⟩

end ChristoffelMinkowski.Pinching
