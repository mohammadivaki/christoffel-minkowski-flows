module

public import ChristoffelMinkowski.NewtonGeometry
public import ChristoffelMinkowski.SupportCriterion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Width comparison for plane curves

On a curve the curvature pinching in Proposition 3.1 does not compare
different directions. Instead we use the conserved mixed integral and
the upper support bound in Lemma 4.2. For a direction u, a body of
width w in that direction and contained in the ball of radius b has
support at most w + b g, where

  g(x) = √(1 + a⁴ − ⟪x,u⟫²).

Here a > 0 and g is the support function of an ellipse. Its radius of
curvature is q = a⁴(1 + a⁴)/g³. Stokes' theorem transfers the derivative
from the support function to g. For a ≤ 1 we have g q ≤ a q + 2a²,
so the error tends to zero uniformly in the chosen direction.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

namespace CurveWidth

open Newton Homotopy
variable (B : WeakLimit.Support (Ambient 1) 1) (u : Directions 1) {a b : ℝ}

private def ellipse (a : ℝ) (x : Ambient 1) := Real.sqrt (1 + a^4 - ⟪x, u.val⟫^2)

private lemma proj_sq (x : Directions 1) : ⟪x.val, u.val⟫^2 ≤ 1 := by
  have h : |⟪x.val, u.val⟫| ≤ 1 := by simpa using abs_real_inner_le_norm x.val u.val
  simpa using pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma radicand (ha : 0 < a) (x : Directions 1) :
    0 < 1 + a^4 - ⟪x.val, u.val⟫^2 :=
  sub_pos.mpr ((proj_sq u x).trans_lt (lt_add_of_pos_right _ (pow_pos ha _)))

private lemma ellipse_smooth (ha : 0 < a) : Smooth (ellipse u a) := by
  intro x
  exact (contDiffAt_const.sub
    ((contDiffAt_id.inner ℝ contDiffAt_const).pow 2)).sqrt (radicand u ha x).ne'

private lemma ellipse_le (ha : a ∈ Ioc (0 : ℝ) 1) (x : Directions 1) :
    ellipse u a x.val ≤ 2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  linarith [pow_le_one₀ ha.1.le ha.2 (n := 4), sq_nonneg (⟪x.val, u.val⟫)]

private lemma pythagoras (x : Directions 1) :
    ⟪x.val, u.val⟫ ^ 2 + ⟪(unitDirection B x 0).val, u.val⟫ ^ 2 = 1 := by
  let d : Tangent x := ⟨u.val - ⟪x.val, u.val⟫ • x.val,
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      simp [inner_sub_right, real_inner_smul_right])⟩
  have he : ⟪basis B x 0, d⟫ = ⟪(unitDirection B x 0).val, u.val⟫ := by
    change ⟪direction B x 0, u.val - ⟪x.val, u.val⟫ • x.val⟫ = ⟪direction B x 0, u.val⟫
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm x.val (direction B x 0), perpendicular,
      mul_zero, sub_zero]
  have h := (basis B x).sum_sq_inner_right d
  rw [Fin.sum_univ_one, he] at h
  rw [h, show ‖d‖ = ‖u.val - ⟪x.val, u.val⟫ • x.val‖ from rfl, norm_sub_sq_real,
    norm_smul, real_inner_smul_right, real_inner_comm u.val x.val]
  simp [sq_abs]
  ring

private lemma second_derivative {z w g : ℝ} (hg : 0 < g) (hs : g^2 = 1 + a^4 - z^2)
    (hc : z^2 + w^2 = 1) :
    (((-w * w + -z * -z) * g - -z * w * (-z * w / g)) / g^2) =
      a^4 * (1 + a^4) / g^3 - g := by
  field_simp
  linear_combination (g^2 - w^2 + (1 + a^4)) * hs - (1 + a^4) * hc

private lemma radius_ellipse (ha : 0 < a) (x : Directions 1) :
    operator B 0 (ellipse u a) x = a^4 * (1 + a^4) / (ellipse u a x.val)^3 := by
  simp only [operator, Fin.sum_univ_one, coeff_zero, one_mul]
  let v := unitDirection B x 0
  have ho : ⟪x.val, v.val⟫ = 0 := perpendicular B x 0
  let c := circle x v ho
  let z := ⟪x.val, u.val⟫
  let w := ⟪v.val, u.val⟫
  let q := fun t => ⟪(c t).val, u.val⟫
  let d := fun t => -Real.sin t * z + Real.cos t * w
  have hq t : HasDerivAt q (d t) t := by
    have H : q = fun t => Real.cos t * z + Real.sin t * w := by
      funext t
      simp only [q, c, circle, z, w, inner_add_left, real_inner_smul_left]
    rw [H]
    exact ((Real.hasDerivAt_cos t).mul_const z).add ((Real.hasDerivAt_sin t).mul_const w)
  have hd : HasDerivAt d (-z) 0 := by
    simpa [d] using! (((Real.hasDerivAt_sin 0).neg.mul_const z).add
      ((Real.hasDerivAt_cos 0).mul_const w))
  let G := fun t => ellipse u a (c t).val
  have hg (t : ℝ) : HasDerivAt G (-q t * d t / G t) t := by
    refine ((((hq t).pow 2).const_sub (1 + a^4)).sqrt (radicand u ha (c t)).ne').congr_deriv ?_
    change _ = _ / Real.sqrt (1 + a^4 - q t ^ 2)
    simp only [Pi.pow_apply]
    ring
  have h₀ : c 0 = x := Subtype.ext (by simp [c, circle])
  have hg₀ : G 0 = ellipse u a x.val := by simp only [G, h₀]
  have hq₀ : q 0 = z := by simp only [q, h₀, z]
  have hd₀ : d 0 = w := by simp [d]
  have hp : 0 < G 0 := Real.sqrt_pos_of_pos (radicand u ha (c 0))
  refine radius_unique (component_radius B (ellipse_smooth u ha) x 0)
    ⟨fun t => -q t * d t / G t, Eventually.of_forall hg, ?_⟩
  refine ((((hq 0).neg.mul hd).div (hg 0) hp.ne')).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.neg_apply, hq₀, hd₀, ← hg₀]
  exact second_derivative hp (by rw [hg₀]; exact Real.sq_sqrt (radicand u ha x).le)
    (pythagoras B u x)

private lemma ellipse_product (ha : a ∈ Ioc (0 : ℝ) 1) (x : Directions 1) :
    ellipse u a x.val * operator B 0 (ellipse u a) x ≤
      a * operator B 0 (ellipse u a) x + 2 * a^2 := by
  rw [radius_ellipse B u ha.1]
  let g := ellipse u a x.val
  have hg : 0 < g := Real.sqrt_pos_of_pos (radicand u ha.1 x)
  have ha' := ha.1
  rcases le_total g a with h | h
  · exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · have hq : g * (a^4 * (1 + a^4) / g^3) ≤ 2 * a^2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      calc
        _ ≤ g * (a^4 * 2) := by
          gcongr
          linarith [pow_le_one₀ ha.1.le ha.2 (n := 4)]
        _ = 2 * a^2 * (a^2 * g) := by ring
        _ ≤ 2 * a^2 * (g^2 * g) := by gcongr
        _ = _ := by ring
    exact hq.trans (le_add_of_nonneg_left (by positivity))

private lemma support_le {K : Set (Ambient 1)}
    (hs : Support.IsSupport K (fun x => B.s x.val)) (hb : 0 < b)
    (hu : ∀ x : Directions 1, B.s x.val ≤ b) (a : ℝ) (x : Directions 1) :
    B.s x.val ≤ Support.width (fun y => B.s y.val) u + b * ellipse u a x.val := by
  obtain ⟨z, hz, he⟩ := (hs x).1
  let c := ⟪x.val, u.val⟫
  let d := x.val - c • u.val
  have hd : ‖d‖^2 = 1 - c^2 := by
    unfold d
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right]
    simp [c, sq_abs]
    ring
  have hd' : ‖d‖ ≤ ellipse u a x.val := Real.le_sqrt_of_sq_le (by
    rw [hd]; unfold c; linarith [show 0 ≤ a^4 by positivity])
  have hc : |c| ≤ 1 := by simpa [c] using abs_real_inner_le_norm x.val u.val
  have hz' : |⟪z, u.val⟫| ≤ Support.width (fun y => B.s y.val) u := by
    have h₁ := hs.inner_le hz u
    have h₂ := hs.inner_le hz (-u)
    rw [coe_neg_sphere, inner_neg_right] at h₂
    unfold Support.width
    dsimp only at h₁ h₂ ⊢
    change -⟪z, u.val⟫ ≤ B.s (-u).val at h₂
    exact abs_le.mpr ⟨by linarith [B.positive u], by linarith [B.positive (-u)]⟩
  have hn := mem_closedBall_zero_iff.mp (hs.subset_ball hb.le hu hz)
  calc
    B.s x.val = c * ⟪z, u.val⟫ + ⟪z, d⟫ := by
      dsimp only at he
      rw [← he, show d = x.val - c • u.val from rfl, inner_sub_right, real_inner_smul_right]; ring
    _ ≤ _ := add_le_add
      ((le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans hz'))
      ((real_inner_le_norm z d).trans (mul_le_mul hn hd' (norm_nonneg _) hb.le))

private lemma operator_support : operator B 0 B.s = fun x => pk 1 (B.radii x) := by
  funext x
  simp only [operator, Fin.sum_univ_one, coeff_zero, one_mul, pk_one]
  have h := radius_unique (component_radius B B.smooth x 0)
    ((B.principal x).choose_spec (unitDirection B x 0) (perpendicular B x 0))
  have he : WeakLimit.tangent x (unitDirection B x 0) (perpendicular B x 0) = basis B x 0 := rfl
  rw [Fin.sum_univ_one, he] at h
  simpa [basis, OrthonormalBasis.inner_eq_ite] using h

private lemma operator_integral (h : Stokes 1) {f : Ambient 1 → ℝ} (hf : Smooth f) :
    (∫ x, operator B 0 f x ∂area 1) = ∫ x, f x.val ∂area 1 := by
  rw [funext (operator_eq B 0 hf)]
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero, pk_zero, one_mul]
  have hd := h B 0 _ _ smooth_one hf
  rw [integral_add (integrable_cont _ hd.1) (integrable_cont _ hf.cont), hd.2, zero_add]

private lemma symmetry (h : Stokes 1) {f : Ambient 1 → ℝ} (hf : Smooth f) :
    (∫ x, f x.val * pk 1 (B.radii x) ∂area 1) =
      ∫ x, B.s x.val * operator B 0 f x ∂area 1 := by
  let Z : Tests 1 (ℝ × ℝ) := {
    F := {
      toFun := fun y x => y.1 * f x + y.2 * B.s x
      map_add' := by intros; funext; simp; ring
      map_smul' := by intros; funext; simp; ring }
    smooth := fun _ x => (contDiffAt_const.mul (hf x)).add (contDiffAt_const.mul (B.smooth x)) }
  have he := (data B Z h 0).symmetricVariation (1, 0) (0, 1)
  have h₁ : Z.F (1, 0) = f := by funext x; change 1 * f x + 0 * B.s x = _; ring
  have h₂ : Z.F (0, 1) = B.s := by funext x; change 0 * f x + 1 * B.s x = _; ring
  change (∫ x, Z.F (1, 0) x.val * operator B 0 (Z.F (0, 1)) x ∂area 1) =
    ∫ x, Z.F (0, 1) x.val * operator B 0 (Z.F (1, 0)) x ∂area 1 at he
  rwa [h₁, h₂, operator_support] at he

private lemma total_le (h : Stokes 1) {f : Ambient 1 → ℝ} (hf : Smooth f)
    (hu : ∀ x : Directions 1, f x.val ≤ b) :
    (∫ x, operator B 0 f x ∂area 1) ≤ (area 1).real univ * b := by
  rw [operator_integral B h hf]
  simpa only [integral_const, smul_eq_mul] using
    integral_mono (integrable_cont (area 1) hf.cont) (integrable_const b) hu

private lemma estimate {K : Set (Ambient 1)}
    (h : Stokes 1) (hB : B.Strict) (hs : Support.IsSupport K (fun x => B.s x.val))
    (hb : 0 < b) (hu : ∀ x : Directions 1, B.s x.val ≤ b)
    (ha : a ∈ Ioc (0 : ℝ) 1) :
    pairing (area 1) (fun x => B.s x.val) (fun x => pk 1 (B.radii x)) ≤
      (3 * b * Support.width (fun x => B.s x.val) u + 2 * b^2 * (a + a^2)) *
        (area 1).real univ := by
  let w := Support.width (fun x => B.s x.val) u
  let s := fun x : Directions 1 => B.s x.val
  let g := fun x : Directions 1 => ellipse u a x.val
  let P := fun x => pk 1 (B.radii x)
  let Q := operator B 0 (ellipse u a)
  let V := (area 1).real univ
  have hw : 0 ≤ w := hs.width_nonneg u
  have hP (x : Directions 1) : 0 < P x := pk_pos le_rfl (hB x)
  have hQ (x : Directions 1) : 0 < Q x := by
    unfold Q
    rw [radius_ellipse B u ha.1]
    have hg : 0 < ellipse u a x.val := Real.sqrt_pos_of_pos (radicand u ha.1 x)
    have ha' := ha.1
    positivity
  have hc : Continuous s := Smooth.cont B.smooth
  have hg : Continuous g := (ellipse_smooth u ha.1).cont
  have hp : Continuous P := (continuous_pk 1).comp B.continuous_radii
  have hq : Continuous Q := operator_cont B h 0 (ellipse_smooth u ha.1)
  have hi := integrable_cont (area 1) hq
  have hi' := integrable_cont (area 1) hp
  have h₁ : (∫ x, P x ∂area 1) ≤ V * b := by
    simpa only [operator_support] using total_le B h B.smooth hu
  have h₂ : (∫ x, Q x ∂area 1) ≤ V * 2 :=
    total_le B h (ellipse_smooth u ha.1) (ellipse_le u ha)
  have hs' (x : Directions 1) : s x ≤ w + b * g x := support_le B u hs hb hu a x
  have h₃ : (∫ x, s x * Q x ∂area 1) ≤ (w + b * a) * (V * 2) + V * (2 * b * a^2) := calc
    _ ≤ ∫ x, (w + b * a) * Q x + 2 * b * a^2 ∂area 1 := by
      refine integral_mono (integrable_cont _ (hc.mul hq))
        ((hi.const_mul _).add (integrable_const _)) (fun x => ?_)
      calc
        s x * Q x ≤ (w + b * g x) * Q x := mul_le_mul_of_nonneg_right (hs' x) (hQ x).le
        _ = w * Q x + b * (g x * Q x) := by ring
        _ ≤ w * Q x + b * (a * Q x + 2 * a^2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (ellipse_product B u ha x) hb.le) _
        _ = _ := by ring
    _ = (w + b * a) * (∫ x, Q x ∂area 1) + V * (2 * b * a^2) := by
      rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
        smul_eq_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left h₂
      (add_nonneg hw (mul_nonneg hb.le ha.1.le))) _
  have h₄ : (∫ x, g x * P x ∂area 1) = ∫ x, s x * Q x ∂area 1 :=
    symmetry B h (ellipse_smooth u ha.1)
  calc
    _ ≤ ∫ x, w * P x + b * (g x * P x) ∂area 1 := by
      refine integral_mono (integrable_cont _ (hc.mul hp))
        ((hi'.const_mul _).add ((integrable_cont _ (hg.mul hp)).const_mul _)) (fun x => ?_)
      exact (mul_le_mul_of_nonneg_right (hs' x) (hP x).le).trans_eq (by ring)
    _ = w * (∫ x, P x ∂area 1) + b * (∫ x, s x * Q x ∂area 1) := by
      have hig : Integrable (fun x => g x * P x) (area 1) := integrable_cont _ (hg.mul hp)
      rw [integral_add (hi'.const_mul _) (hig.const_mul _),
        integral_const_mul, integral_const_mul, h₄]
    _ ≤ w * (V * b) + b * ((w + b * a) * (V * 2) + V * (2 * b * a^2)) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hw) (mul_le_mul_of_nonneg_left h₃ hb.le)
    _ = _ := by unfold w V; ring

/-- In dimension one the mixed integral is at most three times the product
of the upper support bound, a single width and the length of the unit circle. -/
theorem mixed_le {K : Set (Ambient 1)}
    (h : Stokes 1) (hB : B.Strict) (hs : Support.IsSupport K (fun x => B.s x.val))
    (hb : 0 < b) (hu : ∀ x : Directions 1, B.s x.val ≤ b) :
    pairing (area 1) (fun x => B.s x.val) (fun x => pk 1 (B.radii x)) ≤
      3 * b * Support.width (fun x => B.s x.val) u * (area 1).real univ := by
  let f := fun a : ℝ => (3 * b * Support.width (fun x => B.s x.val) u +
    2 * b^2 * (a + a^2)) * (area 1).real univ
  have hc : Continuous f := by unfold f; fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl := ge_of_tendsto ht (eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun _ ha =>
    estimate B u h hB hs hb hu ha)
  simpa only [f, zero_pow (show 2 ≠ 0 by decide), add_zero, mul_zero] using hl

end CurveWidth

/-- The curve case of the width comparison in Lemma 4.2. The constant
is independent of the family and of the chosen directions. -/
theorem curve_width_comparison (h : Newton.Stokes 1)
    (B : WeakLimit.Support (Ambient 1) 1) (hB : B.Strict) {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hu : ∀ x : Directions 1, B.s x.val ≤ b)
    (hl : L ≤ pairing (area 1) (fun x => B.s x.val) (fun x => pk 1 (B.radii x)))
    (u v : Directions 1) :
    Support.width (fun x => B.s x.val) u ≤
      6 * b^2 * (area 1).real univ / L * Support.width (fun x => B.s x.val) v := by
  have hs := Approximation.isSupport_of_radius
    (fun x => (B.smooth x).differentiableAt (by simp)) B.positive (by
      intro x y ho
      obtain ⟨r, hr, h'⟩ := B.strict_hessian hB x y ho
      exact ⟨r, hr.le, h'⟩)
  have he := hl.trans (CurveWidth.mixed_le B v h hB hs hb hu)
  have hw : Support.width (fun x => B.s x.val) u ≤ 2 * b :=
    (add_le_add (hu u) (hu (-u))).trans_eq (two_mul _).symm
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  calc
    _ ≤ 2 * b * L := mul_le_mul_of_nonneg_right hw hL.le
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (mul_pos zero_lt_two hb).le).trans_eq (by ring)

/-- A positive lower bound for the mixed integral and an upper bound
for the supports control the ratio of widths on every member of a family. -/
theorem curve_widths {ι : Type*} (h : Newton.Stokes 1)
    (B : ι → WeakLimit.Support (Ambient 1) 1) (hB : ∀ i, (B i).Strict)
    {b L : ℝ} (hb : 0 < b) (hL : 0 < L)
    (hu : ∀ i, ∀ x : Directions 1, (B i).s x.val ≤ b)
    (hl : ∀ i, L ≤ pairing (area 1) (fun x => (B i).s x.val) (fun x => pk 1 ((B i).radii x))) :
    ∃ C > 0, ∀ i, ∀ u v : Directions 1, Support.width (fun x => (B i).s x.val) u ≤
      C * Support.width (fun x => (B i).s x.val) v := by
  have : Nonempty (Directions 1) := directions_nonempty _
  have hv : 0 < (area 1).real univ := measureReal_univ_pos
  exact ⟨6 * b^2 * (area 1).real univ / L, by positivity, fun i =>
    curve_width_comparison h (B i) (hB i) hb hL (hu i) (hl i)⟩

end ChristoffelMinkowski.Spherical
