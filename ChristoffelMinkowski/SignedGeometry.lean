module

public import ChristoffelMinkowski.DistanceTube
public import ChristoffelMinkowski.Evolution
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

/-!
# Covariant derivatives from signed distance

Let N be the unit gradient of signed distance. Its spatial differential
is the shape operator. The third derivative of signed distance on tangent
vectors is the first covariant derivative of the second fundamental form.
Differentiating in a parallel frame gives three normal corrections. The
commutator of the last two indices is the Ricci identity in Lemma 2.1.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical

open Evolution Continuation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : E → E} {x : E}

/-- The gradient of signed distance on a neighborhood of x. -/
structure UnitGradient (N : E → E) (x : E) : Prop where
  smooth : ContDiffAt ℝ 3 N x
  unit : ∀ᶠ z in 𝓝 x, ⟪N z,N z⟫ = 1
  symmetric : ∀ᶠ z in 𝓝 x, ∀ a b, ⟪fderiv ℝ N z a,b⟫ = ⟪fderiv ℝ N z b,a⟫

namespace UnitGradient

def form (N : E → E) (x a b : E) := ⟪fderiv ℝ N x a,b⟫

def third (N : E → E) (x a b c : E) := ⟪fderiv ℝ (fderiv ℝ N) x c a,b⟫

def fourth (N : E → E) (x a b c d : E) :=
  ⟪fderiv ℝ (fderiv ℝ (fderiv ℝ N)) x d c a,b⟫

variable (hN : UnitGradient N x)

include hN in
theorem near : ∀ᶠ z in 𝓝 x, UnitGradient N z := by
  filter_upwards [hN.smooth.eventually (by simp), hN.unit.eventually_nhds,
    hN.symmetric.eventually_nhds] with z h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

include hN in
theorem differential : ContDiffAt ℝ 2 (fderiv ℝ N) x :=
  hN.smooth.fderiv_right (by norm_num)

include hN in
theorem second : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ N)) x :=
  hN.differential.fderiv_right (by norm_num)

private theorem line (x d : E) : HasDerivAt (fun r : ℝ => x + r • d) d 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x

include hN in
theorem line_derivative (d : E) :
    HasDerivAt (fun r : ℝ => N (x + r • d)) (fderiv ℝ N x d) 0 :=
  (hN.smooth.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt d

include hN in
theorem form_derivative (a b c : E) :
    HasDerivAt (fun r : ℝ => form N (x + r • c) a b) (third N x a b c) 0 := by
  have hd : HasDerivAt (fun r : ℝ => fderiv ℝ N (x + r • c)) (fderiv ℝ (fderiv ℝ N) x c) 0 :=
    (hN.differential.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt c
  simpa only [form, third, map_zero, add_zero, inner_zero_right, zero_add] using
    (hd.clm_apply (hasDerivAt_const _ a)).inner ℝ (hasDerivAt_const _ b)

include hN in
theorem third_derivative (a b c d : E) :
    HasDerivAt (fun r : ℝ => third N (x + r • d) a b c) (fourth N x a b c d) 0 := by
  have hd : HasDerivAt (fun r : ℝ => fderiv ℝ (fderiv ℝ N) (x + r • d))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ N)) x d) 0 :=
    (hN.second.differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt d
  simpa only [third, fourth, map_zero, add_zero, inner_zero_right, zero_add] using
    ((hd.clm_apply (hasDerivAt_const _ c)).clm_apply
      (hasDerivAt_const _ a)).inner ℝ (hasDerivAt_const _ b)

private theorem line_tendsto (x d : E) :
    Tendsto (fun r : ℝ => x + r • d) (𝓝 0) (𝓝 x) := by
  simpa only [zero_smul,add_zero] using (line x d).continuousAt.tendsto

include hN in
theorem third_symm (a b c : E) : third N x a b c = third N x b a c := by
  refine (hN.form_derivative a b c).unique
    ((hN.form_derivative b a c).congr_of_eventuallyEq ?_)
  exact ((line_tendsto x c).eventually hN.symmetric).mono fun _ hz => hz a b

include hN in
theorem codazzi (a b c : E) : third N x a b c = third N x a c b := by
  rw [hN.third_symm, hN.third_symm a c b, third, third,
    hN.smooth.isSymmSndFDerivAt (by norm_num) c b]

include hN in
theorem fourth_symm (a b c d : E) : fourth N x a b c d = fourth N x b a c d := by
  refine (hN.third_derivative a b c d).unique
    ((hN.third_derivative b a c d).congr_of_eventuallyEq ?_)
  exact ((line_tendsto x d).eventually hN.near).mono fun _ hz => hz.third_symm a b c

include hN in
theorem fourth_swap (a b c d : E) : fourth N x a b c d = fourth N x a c b d := by
  refine (hN.third_derivative a b c d).unique
    ((hN.third_derivative a c b d).congr_of_eventuallyEq ?_)
  exact ((line_tendsto x d).eventually hN.near).mono fun _ hz => hz.codazzi a b c

include hN in
theorem fourth_comm (a b c d : E) : fourth N x a b c d = fourth N x a b d c := by
  rw [fourth, fourth, hN.differential.isSymmSndFDerivAt (by simp) d c]

include hN in
theorem form_normal (a : E) : form N x a (N x) = 0 := by
  have hu := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    ((line_tendsto x a).eventually hN.unit : (fun r : ℝ => ⟪N (x + r • a),N (x + r • a)⟫)
      =ᶠ[𝓝 0] fun _ => 1)
  have he := ((hN.line_derivative a).inner ℝ (hN.line_derivative a)).unique hu
  simp only [zero_smul, add_zero, real_inner_comm (fderiv ℝ N x a) (N x)] at he
  unfold form
  linarith

include hN in
theorem third_normal (a b : E) :
    third N x a (N x) b = -⟪fderiv ℝ N x a, fderiv ℝ N x b⟫ := by
  have hd : HasDerivAt (fun r : ℝ => fderiv ℝ N (x + r • b)) (fderiv ℝ (fderiv ℝ N) x b) 0 :=
    (hN.differential.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt b
  have hh := (hd.clm_apply (hasDerivAt_const _ a)).inner ℝ (hN.line_derivative b)
  have hz : HasDerivAt (fun r : ℝ => form N (x + r • b) a (N (x + r • b))) 0 0 :=
    (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
      (((line_tendsto x b).eventually hN.near).mono fun _ hs => hs.form_normal a)
  have he := hh.unique hz
  simp only [map_zero, zero_smul, add_zero] at he
  unfold third
  linarith

def square (N : E → E) (x a b : E) := ⟪fderiv ℝ N x a, fderiv ℝ N x b⟫

def covariantSecond (N : E → E) (x a b c d : E) := fourth N x a b c d +
  form N x a d * square N x b c + form N x b d * square N x a c +
  form N x c d * square N x a b

include hN in
theorem second_symm (a b c d : E) :
    covariantSecond N x a b c d = covariantSecond N x b a c d := by
  rw [covariantSecond, covariantSecond, hN.fourth_symm]
  have he : square N x a b = square N x b a := real_inner_comm _ _
  rw [he]
  ring

include hN in
theorem second_swap (a b c d : E) :
    covariantSecond N x a b c d = covariantSecond N x a c b d := by
  rw [covariantSecond, covariantSecond, hN.fourth_swap]
  have he : square N x b c = square N x c b := real_inner_comm _ _
  rw [he]
  ring

variable {n : ℕ} {e : Fin n → E} {A : Pinching.Frame n}
    (ho : ∀ i j, ⟪e i,e j⟫ = if i = j then 1 else 0)
    (he : ∀ i, fderiv ℝ N x (e i) = A.κ i • e i)

include ho he in
theorem principal (i j : Fin n) : form N x (e i) (e j) = h A i j := by
  rw [form, he, real_inner_smul_left, ho, h, mul_ite, mul_one, mul_zero]

include ho he in
theorem principal_square (i j : Fin n) : square N x (e i) (e j) = A.κ i * h A i j := by
  rw [square, he, he, real_inner_smul_left, real_inner_smul_right, ho, h]
  by_cases h : i = j <;> simp [h]

include hN ho he in
theorem ricci (k i l j : Fin n) : covariantSecond N x (e k) (e i) (e l) (e j) =
    covariantSecond N x (e k) (e i) (e j) (e l) +
    (∑ m, R A l j k m * h A m i) + (∑ m, R A l j i m * h A m k) := by
  have hc (a b : Fin n) : (∑ m, R A l j a m * h A m b) = R A l j a b * A.κ b := by
    simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hs (a b : Fin n) : h A a b = h A b a := by
    by_cases h' : a = b
    · rw [h']
    simp [h, h', Ne.symm h']
  rw [covariantSecond, covariantSecond, hN.fourth_comm, hc, hc]
  simp only [principal ho he, principal_square ho he, R]
  rw [hs j l, hs j k, hs j i, hs l k, hs l i]
  ring

def covariant (hN : UnitGradient N x)
    (ho : ∀ i j, ⟪e i,e j⟫ = if i = j then 1 else 0)
    (he : ∀ i, fderiv ℝ N x (e i) = A.κ i • e i)
    (hT : ∀ i j k, A.T i j k = third N x (e i) (e j) (e k)) : Covariant A where
  d₂ i j k l := covariantSecond N x (e i) (e j) (e k) (e l)
  codazzi i j k := by rw [hT, hT, hN.codazzi]
  swap i j k l := hN.second_swap _ _ _ _
  symm i j k l := hN.second_symm _ _ _ _
  ricci := hN.ricci ho he

variable {r : ℝ} {w a b c : ℝ → E}

theorem form_along (hN : UnitGradient N (w r))
    (hw : HasDerivAt w (c r) r)
    (ha : HasDerivAt a ((-form N (w r) (a r) (c r)) • N (w r)) r)
    (hb : HasDerivAt b ((-form N (w r) (b r) (c r)) • N (w r)) r) :
    HasDerivAt (fun s => form N (w s) (a s) (b s)) (third N (w r) (a r) (b r) (c r)) r := by
  have hd := (hN.differential.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hw
  have hz (v : E) : ⟪fderiv ℝ N (w r) (N (w r)),v⟫ = 0 :=
    (hN.symmetric.self_of_nhds _ _).trans (hN.form_normal v)
  have hz' (v : E) : ⟪fderiv ℝ N (w r) v,N (w r)⟫ = 0 := hN.form_normal v
  apply ((hd.clm_apply ha).inner ℝ hb).congr_deriv
  simp only [Function.comp_apply, third, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, hz, hz', mul_zero, add_zero, zero_add]

theorem third_along (hN : UnitGradient N (w r)) {d : E}
    (hw : HasDerivAt w d r)
    (ha : HasDerivAt a ((-form N (w r) (a r) d) • N (w r)) r)
    (hb : HasDerivAt b ((-form N (w r) (b r) d) • N (w r)) r)
    (hc : HasDerivAt c ((-form N (w r) (c r) d) • N (w r)) r) :
    HasDerivAt (fun s => third N (w s) (a s) (b s) (c s))
      (covariantSecond N (w r) (a r) (b r) (c r) d) r := by
  have hd := (hN.second.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r hw
  apply (((hd.clm_apply hc).clm_apply ha).inner ℝ hb).congr_deriv
  simp only [Function.comp_apply, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_right, show ∀ L M : E →L[ℝ] E, (L + M) (a r) = L (a r) + M (a r) from fun _ _ => rfl,
    show ∀ (c : ℝ) (L : E →L[ℝ] E), (c • L) (a r) = c • L (a r) from fun _ _ => rfl]
  have h₁ : third N (w r) (N (w r)) (b r) (c r) = -square N (w r) (b r) (c r) :=
    (hN.third_symm _ _ _).trans (hN.third_normal _ _)
  have h₂ : third N (w r) (a r) (N (w r)) (c r) = -square N (w r) (a r) (c r) :=
    hN.third_normal _ _
  have h₃ : third N (w r) (a r) (b r) (N (w r)) = -square N (w r) (a r) (b r) :=
    (hN.codazzi _ _ _).trans (hN.third_normal _ _)
  unfold third at h₁ h₂ h₃
  rw [covariantSecond, fourth]
  rw [h₁, h₂, h₃]; ring

end UnitGradient

namespace DistanceTube

variable {n : ℕ} {W : ℝ → Slice n} {t : ℝ} {y : Directions n}

theorem gradient (G : DistanceTube W t y) : UnitGradient (G.N t) ((W t).X y) := by
  have hs : ContDiffAt ℝ 3 (G.N t) ((W t).X y) :=
    (G.smooth.comp (f := fun z => (t,z)) _ (contDiffAt_const.prodMk contDiffAt_id)).of_le
      (by simp)
  refine ⟨hs, G.distance.mono fun _ hx => hx.2.2.1, ?_⟩
  filter_upwards [G.distance.eventually_nhds, hs.eventually (by simp)] with z hz hs
  have hf : ContDiffAt ℝ 1 (fun w => innerSL ℝ (G.N t w)) z :=
    (innerSL ℝ (E := Ambient n)).contDiff.comp_contDiffAt z (hs.of_le (by norm_num))
  have hd : ContDiffAt ℝ 2 (G.d t) z := by
    refine contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ?_, hf⟩
    rw [← eventually_iff_exists_mem]
    filter_upwards [hz] with w hw
    rw [← hw.1]
    exact hw.2.1.hasFDerivAt
  have he : fderiv ℝ (G.d t) =ᶠ[𝓝 z] fun w => innerSL ℝ (G.N t w) := hz.mono fun _ h => h.1
  have H := (innerSL ℝ (E := Ambient n)).hasFDerivAt.comp z
    (hs.differentiableAt (by norm_num)).hasFDerivAt
  intro a b
  have hh := hd.isSymmSndFDerivAt (by simp) a b
  rw [(H.congr_of_eventuallyEq he).fderiv] at hh
  exact hh

end DistanceTube
end ChristoffelMinkowski.Spherical
