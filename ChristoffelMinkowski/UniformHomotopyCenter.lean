module

public import ChristoffelMinkowski.GuanMaData
public import ChristoffelMinkowski.Comparison

/-!
# Translation of arbitrary solutions to the Steiner point

A smooth solution with positive principal radii may be written with
an origin outside the body. The great circle comparison supplies the
supporting points even in this case. A translation into the interior
allows us to apply the estimates for positive representatives. Removing
the first spherical harmonics then eliminates this auxiliary translation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace Real
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

open Homotopy
variable {n k : ℕ} {f : Ambient n → ℝ} {s p : Directions n → ℝ}

/-- The antipodal support inequality follows by comparison on an entire
semicircle. No sign assumption on the function is needed. -/
theorem prescribed_isSupport (hn : 0 < n) (hf : Newton.Smooth f)
    (h : Prescribed k (fun u => f u.val) p) :
    Support.IsSupport (Approximation.body (fun u => f u.val)) (fun u => f u.val) := by
  have hr (u v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) :
      ∃ r ≥ 0, HasRadius u v ho (fun w => f w.val) r := by
    obtain ⟨_,⟨hp,_,he⟩,_⟩ := h u
    exact ⟨_, Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _), he v ho⟩
  intro u
  let L := fderiv ℝ f u.val
  let x := (f u.val - L u.val) • u.val + (toDual ℝ (Ambient n)).symm L
  have hx : ⟪x,u.val⟫ = f u.val := by
    simp [x, inner_add_left, real_inner_smul_left, toDual_symm_apply]
  have hc (v : Directions n) (ho : ⟪u.val,v.val⟫ = 0) (T : ℝ) (hT : T ∈ Icc 0 π) :
      ⟪x,(circle u v ho T).val⟫ ≤ f (circle u v ho T).val := by
    have hv : ⟪x,v.val⟫ = L v.val := by
      simp [x, inner_add_left, real_inner_smul_left, toDual_symm_apply, ho]
    let c := fun t => (circle u v ho t).val
    have h₀ : c 0 = u.val := by simp [c, circle]
    have hd : HasDerivAt c v.val 0 := by
      simpa [c, circle] using!
        (((Real.hasDerivAt_cos 0).smul_const u.val).add ((Real.hasDerivAt_sin 0).smul_const v.val))
    have hd' : HasFDerivAt f L (c 0) := by
      rw [h₀]
      exact ((hf u).differentiableAt (by simp)).hasFDerivAt
    have hm := Approximation.comparison (g := f ∘ c) hT
      (Approximation.radius_along_circle hr u v ho)
    rw [(hd'.comp_hasDerivAt 0 hd).deriv, Function.comp_apply, h₀] at hm
    change ⟪x, cos T • u.val + sin T • v.val⟫ ≤ _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hx, hv, mul_comm, mul_comm (sin T)]
    exact hm
  refine ⟨⟨x, ?_, hx⟩, ?_⟩
  · intro w
    rcases Approximation.circle_or_parallel u w with rfl | rfl | ⟨v,ho,T,hT,rfl⟩
    · exact hx.le
    · obtain ⟨_,⟨_,e,_⟩,_⟩ := h u
      let i : Fin n := ⟨0,hn⟩
      let v : Directions n := ⟨e i, by rw [mem_sphere, dist_zero_right]; exact e.norm_eq_one i⟩
      have ho : ⟪u.val,v.val⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).prop
      simpa [circle] using hc v ho π ⟨pi_pos.le,le_rfl⟩
    · exact hc v ho T hT
  · rintro _ ⟨y,hy,rfl⟩
    exact hy u

/-- A positive representative exists for every smooth strictly convex solution. -/
theorem prescribed_positive_translate (hk : 0 < k) (hkn : k ≤ n) (hf : Newton.Smooth f)
    (h : Prescribed k (fun u => f u.val) p) :
    ∃ z : Ambient n, ∀ u : Directions n, 0 < f u.val - ⟪z,u.val⟫ := by
  have hs := prescribed_isSupport (hk.trans_le hkn) hf h
  obtain ⟨u⟩ := directions_nonempty n
  obtain ⟨x,hx,_⟩ := (hs u).1
  let g := fun y => f y - ⟪x,y⟫
  have hn (w : Directions n) : 0 ≤ g w.val := sub_nonneg.mpr (hx w)
  have hg : Newton.Smooth g := fun w =>
    (hf w).sub (contDiffAt_const.inner ℝ contDiffAt_id)
  have hd (w : Directions n) := (hg w).differentiableAt (by simp)
  obtain ⟨r,⟨hr,e,he⟩,_⟩ := h.translate x u
  have hne : (fun w : Directions n => g w.val) ≠ (fun _ => 0) :=
    WeakLimit.support_ne_zero hk (pk_pos hkn hr) he
  obtain ⟨v,hv⟩ := Function.ne_iff.mp hne
  obtain ⟨y,hy,hyv⟩ := (hs v).1
  have hyx : y - x ≠ 0 := by
    intro heq
    apply hv
    change f v.val - ⟪x,v.val⟫ = 0
    change ⟪y,v.val⟫ = f v.val at hyv
    rw [← hyv,sub_eq_zero.mp heq,sub_self]
  have hb : y - x ∈ Approximation.body (fun w => g w.val) := by
    intro w
    rw [inner_sub_left]
    exact sub_le_sub (hy w) le_rfl
  refine ⟨x + (1/2 : ℝ) • (y - x),fun w => ?_⟩
  rw [inner_add_left,← sub_sub]
  exact WeakLimit.midpoint_positive hn hd hb hyx w

/-- The Steiner point is the unique translation removing the first spherical harmonics. -/
def steinerPoint (s : Directions n → ℝ) : Ambient n :=
  (LinearEquiv.ofBijective (GuanMa.gram n) (GuanMa.gram_bijective n)).symm
    (∫ u : Directions n, s u • u.val ∂area n)

/-- Support after translation to the Steiner point. -/
def atSteiner (s : Directions n → ℝ) (u : Directions n) := s u - ⟪steinerPoint s,u.val⟫

theorem steinerPoint_iff (hs : Continuous s) (z : Ambient n) :
    (∫ u : Directions n, (s u - ⟪z,u.val⟫) • u.val ∂area n) = 0 ↔ z = steinerPoint s := by
  have hi : Integrable (fun u : Directions n => s u • u.val) (area n) :=
    (hs.smul continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz : Integrable (fun u : Directions n => ⟪z,u.val⟫ • u.val) (area n) :=
    ((continuous_const.inner (𝕜 := ℝ) continuous_subtypeVal).smul
      continuous_subtypeVal).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L := LinearEquiv.ofBijective (GuanMa.gram n) (GuanMa.gram_bijective n)
  simp only [sub_smul]
  rw [integral_sub hi hz, sub_eq_zero, eq_comm]
  exact L.eq_symm_apply.symm

theorem atSteiner_of_translate (hs : Continuous s) (B : WeakLimit.Support (Ambient n) n)
    (hb : B.Strict) (z : Ambient n) (he : ∀ u : Directions n, B.s u.val = s u - ⟪z,u.val⟫) :
    ∀ u : Directions n, (GuanMa.normalize B hb).s u.val = atSteiner s u := by
  have h (u : Directions n) :
      s u - ⟪z + GuanMa.steiner B,u.val⟫ = GuanMa.shifted B (GuanMa.steiner B) u.val := by
    rw [inner_add_left,← sub_sub,← he]
    rfl
  have hc : z + GuanMa.steiner B = steinerPoint s := by
    apply (steinerPoint_iff hs _).mp
    simp_rw [h]
    exact (GuanMa.steiner_iff _ _).mpr rfl
  intro u
  rw [atSteiner,← hc,h]
  rfl

/-- Transfer from a solution written with an arbitrary origin to the
positive representative used for the elliptic estimates. -/
theorem prescribed_representative (hk : 0 < k) (hkn : k ≤ n) (hf : Newton.Smooth f)
    {ψ : Ambient n → ℝ} (h : Prescribed k (fun u => f u.val) (fun u => ψ u.val)) :
    ∃ (B : WeakLimit.Support (Ambient n) n) (hb : B.Strict), B.Solves k ψ ∧
      ∀ u : Directions n, (GuanMa.normalize B hb).s u.val = atSteiner (fun w => f w.val) u := by
  obtain ⟨z,hz⟩ := prescribed_positive_translate hk hkn hf h
  choose r hr he using h.translate z
  let B : WeakLimit.Support (Ambient n) n := {
    s := fun x => f x - ⟪z,x⟫
    smooth := fun u => (hf u).sub (contDiffAt_const.inner ℝ contDiffAt_id)
    positive := hz
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => ((hr u).reorder (Tuple.sort _)).2 }
  have hb : B.Strict := fun u i => (hr u).1 _
  exact ⟨B,hb,fun u => (pk_perm k (r u) (Tuple.sort _)).trans (he u),
    atSteiner_of_translate hf.cont B hb z (fun _ => rfl)⟩

end ChristoffelMinkowski.Spherical
