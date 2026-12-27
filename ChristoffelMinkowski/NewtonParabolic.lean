module

public import ChristoffelMinkowski.HessianDensity
import Mathlib.Tactic.Linarith

/-!
# Ellipticity of the kth root of the Euclidean Hessian operator

On the open cone the matrix derivative is a positive multiple of the
Newton tensor. We use the uniform bounds for this tensor and the concavity
theorem in PaperLib.
-/

@[expose] public section
noncomputable section

open Set Metric Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.Hessian
open ProductSupport TauCeti.PDE

variable {d k : ℕ} {R S : Mat d}

def cone (d k : ℕ) := {M : Mat d | ∀ j, 1 ≤ j → j ≤ k → 0 < elemSymmMatrix j M}

def root (k : ℕ) (M : Mat d) := elemSymmMatrix k M ^ ((k : ℝ)⁻¹)

private theorem compose_linear {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X] {f : Y → ℝ}
    (hf : ContDiff ℝ ∞ f) (L : X →ₗ[ℝ] Y) : ContDiff ℝ ∞ (f ∘ L) :=
  hf.comp L.toContinuousLinearMap.contDiff

/-- The two libraries use the operator and entrywise norms, respectively. -/
theorem density_smooth (k : ℕ) : ContDiff ℝ ∞ (elemSymmMatrix (N := d) k) :=
  @compose_linear (Mat d) (Mat d) _ _ Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
    _ _ (contDiff_elemSymmMatrix (N := d) k) LinearMap.id

theorem cone_open (d k : ℕ) : IsOpen (cone d k) := by
  have he : cone d k = ⋂ j ∈ Finset.Icc 1 k, {M : Mat d | 0 < elemSymmMatrix j M} := by
    ext M
    simp [cone]
  rw [he]
  exact isOpen_biInter_finset fun j _ =>
    isOpen_lt continuous_const (density_smooth (d := d) j).continuous

theorem mem_cone (hr : R.IsSymm) : R ∈ cone d k ↔ IsStrictKAdmKW k R := by
  rw [isStrictKAdmKW_iff, Matrix.isHermitian_iff_isSymm, and_iff_right hr]
  rfl

theorem cone_segment (hkd : k ≤ d) (hr : R.IsSymm) (hs : S.IsSymm)
    (hR : R ∈ cone d k) (hS : S ∈ cone d k) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (1-θ) • R + θ • S ∈ cone d k := by
  rcases hθ.1.eq_or_lt with he|h₀
  · simpa [← he] using hR
  rcases hθ.2.eq_or_lt with he|h₁
  · simpa [he] using hS
  exact (mem_cone ((hr.smul _).add (hs.smul _))).mpr (isStrictKAdmissibleMatrix_add hkd
    (isStrictKAdmissibleMatrix_smul (sub_pos.mpr h₁) ((mem_cone hr).mp hR))
    (isStrictKAdmissibleMatrix_smul h₀ ((mem_cone hs).mp hS)))

theorem concave (hk : 0 < k) (hkd : k ≤ d) (hr : R.IsSymm) (hs : S.IsSymm)
    (hR : R ∈ cone d k) (hS : S ∈ cone d k) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (1-θ) * root k R + θ * root k S ≤ root k ((1-θ) • R + θ • S) :=
  (concaveOn_rpow_elemSymmMatrix hk hkd).2
    ((mem_cone hr).mp hR).isKAdmissibleMatrix ((mem_cone hs).mp hS).isKAdmissibleMatrix
    (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel _ _)

theorem smooth (hk : 0 < k) (hR : R ∈ cone d k) :
    ContDiffAt ℝ ∞ (root k) R :=
  (density_smooth (d := d) k).contDiffAt.rpow_const_of_ne (hR k hk le_rfl).ne'

def factor (k : ℕ) (M : Mat d) :=
  (k : ℝ)⁻¹ * elemSymmMatrix k M ^ ((k : ℝ)⁻¹ - 1)

theorem factor_pos (hk : 0 < k) (hR : R ∈ cone d k) : 0 < factor k R :=
  mul_pos (inv_pos.mpr (by exact_mod_cast hk)) (Real.rpow_pos_of_pos (hR k hk le_rfl) _)

theorem factor_continuous (hk : 0 < k) (hR : R ∈ cone d k) :
    ContinuousAt (factor k) R :=
  continuousAt_const.mul ((density_smooth (d := d) k).continuous.continuousAt.rpow_const
    (Or.inl (hR k hk le_rfl).ne'))

theorem linearization (hk : 0 < k) (hR : IsStrictKAdmKW k R) (b : ℝ) :
    matrixPartialDeriv (fun M => root k M - b) R = factor k R • kwNewtonTensor (k-1) R := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨hH,hpos⟩ := (isStrictKAdmKW_iff _ _).mp hR
  have hsym := (kwNewtonTensor_isHermitian m hH).isSymm
  ext i j
  have hh := kw_hasDerivAt_elemSymm_add m R (Matrix.single i j 1) 0
  have hd := (hh.rpow_const (p := ((↑(m+1 : ℕ) : ℝ)⁻¹))
    (Or.inl (by simpa using (hpos _ hk le_rfl).ne'))).sub_const b
  rw [matrixPartialDeriv_def,Matrix.of_apply]
  unfold root factor
  rw [hd.deriv]
  simp only [zero_smul,add_zero,trace_mul_single,MulOpposite.op_one,one_smul,
    Matrix.smul_apply, Nat.succ_eq_add_one,Nat.add_sub_cancel,smul_eq_mul,hsym.apply i j]
  ring

private theorem dot (A : Mat d) (v : Vec d) :
    ∑ i, ∑ j, A i j * v i * v j = v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem square (v : Vec d) : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private theorem isParabolic {A : Mat d} {a b l L c : ℝ}
    (hs : A.IsSymm) (ha : 0 < a) (hb : a ≤ b) (hl : 0 < l)
    (hc : c ∈ Icc l L) (hp : ∀ v, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧
      v ⬝ᵥ (A *ᵥ v) ≤ b * (v ⬝ᵥ v)) :
    IsUniformlyParabolicMatrix (l*a) (L*b) (c • A) := by
  have hL := hc.1.trans hc.2
  rw [isUniformlyParabolicMatrix_iff]
  refine ⟨mul_pos hl ha,mul_le_mul hL hb ha.le (hl.le.trans hL),hs.smul _, fun v => ?_⟩
  have h := hp v.ofLp
  rw [square] at h
  have hc' := hl.le.trans hc.1
  rw [dot,Matrix.smul_mulVec, dotProduct_smul,smul_eq_mul, mul_assoc l,mul_assoc L]
  exact ⟨mul_le_mul hc.1 h.1 (by positivity) hc',
    mul_le_mul hc.2 h.2 ((show 0 ≤ a * ‖v‖ ^ 2 by positivity).trans h.1) (hl.le.trans hL)⟩

theorem ellipticity (hk : 0 < k) (hkd : k ≤ d) {K : Set (Mat d)} (hc : IsCompact K)
    (hK : ∀ R ∈ K, IsStrictKAdmKW k R) :
    ∃ lam upl, 0 < lam ∧ lam ≤ upl ∧ ∀ R ∈ K, ∀ b : ℝ,
      IsUniformlyParabolicMatrix lam upl (matrixPartialDeriv (fun M => root k M - b) R) := by
  rcases K.eq_empty_or_nonempty with rfl|hne
  · exact ⟨1,1,one_pos,le_rfl,by simp⟩
  have hM (M) (h : M ∈ K) := (isStrictKAdmKW_iff _ _).mp (hK M h)
  have he : ContinuousOn (factor k) K := fun M h =>
    (factor_continuous hk (hM M h).2).continuousWithinAt
  obtain ⟨X,hX,hx⟩ := hc.exists_isMinOn hne he
  obtain ⟨Y,hY,hy⟩ := hc.exists_isMaxOn hne he
  have hl := factor_pos hk (hM X hX).2
  have hL := hx hY
  obtain ⟨a,b,ha,hb,hp⟩ := exists_uniform_ellipticity_newtonTensor_on_compact
    (m := k-1) hkd (by omega) hc hK
  refine ⟨factor k X*a, factor k Y*b, mul_pos hl ha, mul_le_mul hL hb ha.le (hl.le.trans hL),
    fun M h c => ?_⟩
  rw [linearization hk (hK M h)]
  exact isParabolic (kwNewtonTensor_isHermitian _ (hM M h).1).isSymm ha hb hl
    ⟨hx h,hy h⟩ (hp M h)

end ChristoffelMinkowski.Spherical.Hessian
