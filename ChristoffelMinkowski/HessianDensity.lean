module

public import ChristoffelMinkowski.SupportSpectrum
public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.GardingCone
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The elementary symmetric function in the Euclidean equation

The determinant identity for a rectangular matrix removes the zero
eigenvalues in the radial direction and the parameter directions. All
elementary symmetric functions use the normalization of (1.1).
-/

@[expose] public section
noncomputable section

open Set Metric Matrix Polynomial Finset
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Spherical.ProductSupport
open Newton Continuation TauCeti.PDE

variable {n d k : ℕ}

theorem density_mul_comm (k : ℕ) (A : Matrix (Fin d) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ) :
    elemSymmMatrix k (A * B) = elemSymmMatrix k (B * A) := by
  rw [← elemSymmMatrixR_real, ← elemSymmMatrixR_real k (B * A),
    elemSymmMatrixR_eq_coeff_det, elemSymmMatrixR_eq_coeff_det, Matrix.map_mul,
    Matrix.map_mul, ← Matrix.smul_mul, Matrix.det_one_add_mul_comm, Matrix.mul_smul]

theorem density_diagonal (r : Fin n → ℝ) (hk : k ≤ n) :
    elemSymmMatrix k (diagonal r) = pk k r := by
  let s := univ.val.map r
  have hc : Multiset.card s = n := by simp [s]
  have h : (diagonal r).charpoly = (s.map fun t : ℝ => X - C t).prod := by
    rw [Matrix.charpoly_diagonal]
    simp [s,Finset.prod_eq_multiset_prod,Function.comp_def]
  rw [elemSymmMatrix_of_le hk, h, Multiset.prod_X_sub_C_coeff s (by omega), hc,
    Nat.sub_sub_self hk, ← mul_assoc, ← mul_pow]
  rw [pk,← Finset.esymm_map_val]
  simp [s]

theorem density_spectral {e : Fin n → Vec d} (he : e ∈ frames d n)
    (r : Fin n → ℝ) (hk : k ≤ n) : elemSymmMatrix k (spectral e r) = pk k r := by
  rw [spectral,density_mul_comm,← Matrix.mul_assoc,
    show (columns e)ᵀ * columns e = 1 from he, Matrix.one_mul,density_diagonal r hk]

theorem density_hessian (B : WeakLimit.Support (Ambient n) n) (a : Param n)
    (hs : B.Strict) {x : E n} (hx : point n x ≠ 0) (u : Directions n)
    (hu : unit (point n x) = u.val) (hk : k ≤ n) :
    elemSymmMatrix k (hessianMatrix (f B a) x) = ‖point n x‖⁻¹ ^ k * pk k (B.radii u) := by
  rw [matrix B u a hs hx hu, density_spectral (frame_mem B u) _ hk, pk_scale]

theorem symmetric (e : Fin n → Vec d) (r : Fin n → ℝ) : (spectral e r).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  apply Matrix.ext
  intro i j
  rw [Matrix.transpose_apply,spectral_apply,spectral_apply]
  exact sum_congr rfl fun _ _ => by ring

/-- The order two estimates and the positive lower bound on the density
restrict the ordered radii to this compact set. -/
def radiiSet (n k : ℕ) (δ R : ℝ) : Set (Fin n → ℝ) :=
  (univ.pi fun _ => Icc 0 R) ∩ {r | δ ≤ pk k r}

theorem radii_compact (n k : ℕ) (δ R : ℝ) : IsCompact (radiiSet n k δ R) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_pk k))

theorem lower_degrees {r : Fin n → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hp : 0 < pk k r) {j : ℕ} (hj : j ≤ k) : 0 < pk j r := by
  obtain ⟨s,hs,hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp.ne'
  obtain ⟨t,ht,ht'⟩ := Finset.exists_subset_card_eq
    (hj.trans_eq (Finset.mem_powersetCard.mp hs).2.symm)
  exact Finset.sum_pos' (fun _ _ => Finset.prod_nonneg fun i _ => hr i)
    ⟨t, mem_powersetCard.mpr ⟨subset_univ _,ht'⟩, Finset.prod_pos fun i hi =>
      (hr i).lt_of_ne (Finset.prod_ne_zero_iff.mp hh i (ht hi)).symm⟩

def matrices (d n k : ℕ) (δ R : ℝ) : Set (Mat d) :=
  (fun w : (Fin n → Vec d) × (Fin n → ℝ) × ℝ =>
    spectral w.1 (fun i => w.2.2⁻¹ * w.2.1 i)) ''
      (frames d n ×ˢ radiiSet n k δ R ×ˢ Icc (1/2 : ℝ) 2)

theorem matrices_compact (d n k : ℕ) (δ R : ℝ) : IsCompact (matrices d n k δ R) := by
  apply ((frames_compact _ _).prod ((radii_compact _ _ _ _).prod isCompact_Icc)).image_of_continuousOn
  intro w hw
  have hz : w.2.2 ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hw.2.2.1).ne'
  apply continuous_spectral.continuousAt.comp_continuousWithinAt
    (f := fun z : (Fin n → Vec d) × (Fin n → ℝ) × ℝ => (z.1,fun i => z.2.2⁻¹ * z.2.1 i))
  exact (continuousAt_fst.prodMk (continuousAt_pi.mpr fun i =>
    (continuousAt_snd.snd.inv₀ hz).mul ((continuous_apply i).continuousAt.comp
      continuousAt_snd.fst))).continuousWithinAt

theorem matrices_strict {δ R : ℝ} (hδ : 0 < δ) (hk : k ≤ n) (M : Mat d)
    (hM : M ∈ matrices d n k δ R) : IsStrictKAdmKW k M := by
  obtain ⟨⟨e,r,ρ⟩,⟨he,hr,hρ⟩,rfl⟩ := hM
  rw [isStrictKAdmKW_iff]
  refine ⟨symmetric _ _, fun j _ hj => ?_⟩
  have hp := lower_degrees (fun i => (hr.1 i (mem_univ i)).1) (hδ.trans_le hr.2) hj
  have ht : 0 < ρ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) hρ.1
  rw [density_spectral he _ (hj.trans hk),pk_scale]
  exact mul_pos (pow_pos (inv_pos.mpr ht) _) hp

end ChristoffelMinkowski.Spherical.ProductSupport
