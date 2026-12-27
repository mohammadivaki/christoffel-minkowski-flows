module

public import ChristoffelMinkowski.Orbit
public import ChristoffelMinkowski.NewtonCodazzi

/-!
# Smooth functions on the sphere with the C² norm

The three coordinates are the values of the homogeneous extension and
its first two ambient derivatives on the sphere. The product norm is the
maximum of the three uniform norms. We require smoothness near the sphere
and take the subspace norm without completing the space.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Spherical

namespace Space

variable {n : ℕ}

theorem extend_add (s t : C(Directions n, ℝ)) : extend (s + t) = extend s + extend t := by
  funext x
  obtain ⟨a, u, he⟩ := extend_eval x
  simp only [Pi.add_apply, he, add_apply, mul_add]

theorem extend_smul (a : ℝ) (s : C(Directions n, ℝ)) : extend (a • s) = a • extend s := by
  funext x
  obtain ⟨b, u, he⟩ := extend_eval x
  simp only [Pi.smul_apply, he, smul_apply, smul_eq_mul, mul_left_comm]

theorem extend_linear (c : Ambient n) : extend (linear n c) = fun w => ⟪c, w⟫ := by
  funext w
  by_cases hw : w = 0
  · simp [hw, extend]
  rw [extend, dite_eq_right hw]
  change ‖w‖ * ⟪c, ‖w‖⁻¹ • w⟫ = _
  rw [real_inner_smul_right, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hw)]

private theorem near_diff {f : Ambient n → ℝ} {w : Ambient n}
    (hf : ContDiffAt ℝ ∞ f w) : ∀ᶠ x in 𝓝 w, DifferentiableAt ℝ f x := by
  have hc : ContDiffAt ℝ 1 f w := hf.of_le (by simp)
  exact (hc.eventually (by simp)).mono fun _ h => h.differentiableAt one_ne_zero

private theorem second_add {f g : Ambient n → ℝ} {w : Ambient n}
    (hf : ContDiffAt ℝ ∞ f w) (hg : ContDiffAt ℝ ∞ g w) :
    fderiv ℝ (fderiv ℝ (f + g)) w =
      fderiv ℝ (fderiv ℝ f) w + fderiv ℝ (fderiv ℝ g) w := by
  have he : fderiv ℝ (f + g) =ᶠ[𝓝 w] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [near_diff hf, near_diff hg] with x hx hy
    exact fderiv_add hx hy
  rw [he.fderiv_eq, fderiv_add ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
    ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]

private theorem second_smul {f : Ambient n → ℝ} {w : Ambient n}
    (hf : ContDiffAt ℝ ∞ f w) (a : ℝ) :
    fderiv ℝ (fderiv ℝ (a • f)) w = a • fderiv ℝ (fderiv ℝ f) w := by
  have he : fderiv ℝ (a • f) =ᶠ[𝓝 w] a • fderiv ℝ f := by
    filter_upwards [near_diff hf] with x hx
    exact fderiv_const_smul hx a
  rw [he.fderiv_eq, fderiv_const_smul
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))]

abbrev Form (n : ℕ) := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ

-- Specify the usual instances explicitly for continuous fields of bilinear forms.
instance : NormedAddCommGroup C(Directions n, Form n) :=
  ContinuousMap.instNormedAddCommGroup (α := Directions n) (E := Form n)

instance : NormedSpace ℝ C(Directions n, Form n) :=
  ContinuousMap.normedSpace (α := Directions n) (E := Form n) (𝕜 := ℝ)

instance : ContinuousAdd (Form n) :=
  (inferInstance : IsTopologicalAddGroup (Form n)).toContinuousAdd

abbrev Jets (n : ℕ) := C(Directions n, ℝ) × C(Directions n, Ambient n →L[ℝ] ℝ) ×
  C(Directions n, Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ)

/-- The graph of the first and second derivatives of the extension. -/
def graph (n : ℕ) : Submodule ℝ (Jets n) where
  carrier := {y | Newton.Smooth (extend y.1) ∧
    (∀ u : Directions n, y.2.1 u = fderiv ℝ (extend y.1) u.val) ∧
    (∀ u : Directions n, y.2.2 u = fderiv ℝ (fderiv ℝ (extend y.1)) u.val)}
  zero_mem' := by
    have hz : extend (0 : C(Directions n, ℝ)) = fun _ => 0 := by
      funext w
      obtain ⟨a, u, he⟩ := extend_eval w
      simp [he]
    simp only [mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, hz]
    exact ⟨fun _ => contDiffAt_const, fun _ => by simp, fun _ => by simp⟩
  add_mem' := by
    rintro y w ⟨hy, hy₁, hy₂⟩ ⟨hw, hw₁, hw₂⟩
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, extend_add, add_apply]
    refine ⟨fun u => (hy u).add (hw u), fun u => ?_, fun u => ?_⟩
    · rw [hy₁, hw₁, fderiv_add ((hy u).differentiableAt (by simp))
        ((hw u).differentiableAt (by simp))]
    · rw [hy₂, hw₂, second_add (hy u) (hw u)]
  smul_mem' := by
    rintro a y ⟨hy, hy₁, hy₂⟩
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, extend_smul, smul_apply]
    refine ⟨fun u => (hy u).const_smul a, fun u => ?_, fun u => ?_⟩
    · rw [hy₁, fderiv_const_smul ((hy u).differentiableAt (by simp))]
    · rw [hy₂, second_smul (hy u)]

end Space

/-- Smooth sphere functions with the maximum of the three uniform norms. -/
abbrev Space (n : ℕ) := ↥(Space.graph n)

namespace Space

variable {n : ℕ}

instance : NormedSpace ℝ (Space n) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (E := Jets n) (graph n)

def S (n : ℕ) : Space n →L[ℝ] C(Directions n, ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (graph n).subtypeL

def first (n : ℕ) : Space n →L[ℝ] C(Directions n, Ambient n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (graph n).subtypeL)

def second (n : ℕ) : Space n →L[ℝ] C(Directions n, Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (graph n).subtypeL)

theorem smooth (y : Space n) : Newton.Smooth (extend (S n y)) := y.prop.1

theorem first_apply (y : Space n) (u : Directions n) :
    first n y u = fderiv ℝ (extend (S n y)) u.val := y.prop.2.1 u

theorem second_apply (y : Space n) (u : Directions n) :
    second n y u = fderiv ℝ (fderiv ℝ (extend (S n y))) u.val := y.prop.2.2 u

theorem injective (n : ℕ) : Function.Injective (S n) := by
  intro y w h
  apply Subtype.ext
  refine Prod.ext h (Prod.ext (ContinuousMap.ext fun u => ?_) (ContinuousMap.ext fun u => ?_))
  · change first n y u = first n w u
    rw [first_apply, first_apply, h]
  · change second n y u = second n w u
    rw [second_apply, second_apply, h]

theorem lift (s : C(Directions n, ℝ)) (hs : Newton.Smooth (extend s)) :
    ∃ y : Space n, S n y = s := by
  let d : C(Directions n, Ambient n →L[ℝ] ℝ) := ⟨fun u => fderiv ℝ (extend s) u.val,
    continuous_iff_continuousAt.mpr fun u =>
      ((hs u).fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (f := Subtype.val) continuous_subtypeVal.continuousAt⟩
  let dd : C(Directions n, Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ) :=
    ⟨fun u => fderiv ℝ (fderiv ℝ (extend s)) u.val,
      continuous_iff_continuousAt.mpr fun u =>
        (((hs u).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt.comp
          (f := Subtype.val) continuous_subtypeVal.continuousAt⟩
  exact ⟨⟨(s, d, dd), hs, fun _ => rfl, fun _ => rfl⟩, rfl⟩

theorem smooth_linear (c : Ambient n) : Newton.Smooth (extend (linear n c)) := by
  rw [extend_linear]
  exact fun _ => contDiffAt_const.inner ℝ contDiffAt_id

/-- Translations of the body add restrictions of linear functions. -/
def L (n : ℕ) : Ambient n →ₗ[ℝ] Space n where
  toFun c := (lift (linear n c) (smooth_linear c)).choose
  map_add' c d := by
    apply injective n
    rw [map_add (S n), (lift _ (smooth_linear (c + d))).choose_spec,
      (lift _ (smooth_linear c)).choose_spec, (lift _ (smooth_linear d)).choose_spec, map_add]
  map_smul' a c := by
    apply injective n
    rw [map_smul (S n), (lift _ (smooth_linear (a • c))).choose_spec,
      (lift _ (smooth_linear c)).choose_spec, map_smul]
    rfl

theorem restrict (c : Ambient n) : S n (L n c) = linear n c :=
  (lift _ (smooth_linear c)).choose_spec

theorem dist_eq (y w : Space n) :
    dist y w = max (dist (S n y) (S n w))
      (max (dist (first n y) (first n w)) (dist (second n y) (second n w))) := rfl

private theorem dist_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f g : Ambient n → F) (x : Ambient n) :
    dist (iteratedFDeriv ℝ (m + 1) f x) (iteratedFDeriv ℝ (m + 1) g x) =
      dist (iteratedFDeriv ℝ m (fderiv ℝ f) x) (iteratedFDeriv ℝ m (fderiv ℝ g) x) := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
  exact (continuousMultilinearCurryRightEquiv' ℝ m (Ambient n) F).symm.isometry.dist_eq _ _

private theorem dist_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f g : Ambient n → F) (x : Ambient n) :
    dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 g x) = dist (f x) (g x) := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
    dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]

/-- A common bound for the distances of jets of orders 0, 1 and 2
bounds the distance in the space of smooth sphere functions. -/
theorem norm_bound (y w : Space n) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ m : ℕ, m ≤ 2 → ∀ u : Directions n,
      dist (iteratedFDeriv ℝ m (extend (S n y)) u.val)
           (iteratedFDeriv ℝ m (extend (S n w)) u.val) ≤ δ) : dist y w ≤ δ := by
  rw [dist_eq, max_le_iff, max_le_iff]
  refine ⟨(ContinuousMap.dist_le hδ.le).mpr fun u => ?_,
    (ContinuousMap.dist_le hδ.le).mpr fun u => ?_,
    (ContinuousMap.dist_le hδ.le).mpr fun u => ?_⟩
  · simpa only [dist_zero, extend_dir] using h 0 (by decide) u
  · rw [first_apply, first_apply]
    have h₁ := h 1 (by decide) u
    rw [dist_succ 0, dist_zero] at h₁
    exact h₁
  · rw [second_apply, second_apply]
    have h₂ := h 2 le_rfl u
    rw [dist_succ 1, dist_succ 0, dist_zero] at h₂
    exact h₂

end Space
end ChristoffelMinkowski.Spherical
