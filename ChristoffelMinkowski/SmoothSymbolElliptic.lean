module

public import ChristoffelMinkowski.SmoothSymbolLinear

/-!
# Uniform parabolicity in the compact range

The linearization is the sum of the radial square and the positive
weighted squares of the principal directions, multiplied by v.
The lower bound for the angle gives a uniform lower bound on
this sum in all ambient directions.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff Matrix Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.SmoothSymbol

open Spherical Pinching TauCeti.PDE SpatialSchauder BellmanChart
open PaperLib.Analysis.PDE.EvansKrylov

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
  {P : Continuation.Bounds} {q : Jets (n+1)} {a b : Fin n → Ambient n} {N : Ambient n}

variable {κ : Fin n → ℝ} {l L d V : ℝ} {B : MatField (n+1)}

theorem scaled_parabolic (h : Parabolic.Coefficients l L 0 B 0)
    (hl : 0 < l) (hL : l ≤ L) (hd : d ∈ Icc 1 V) :
    IsUniformlyParabolicMatrix l (V * L) (d • B) := by
  have hL' := hl.le.trans hL
  have hv := hd.1.trans hd.2
  refine isUniformlyParabolicMatrix_iff.mpr ⟨hl,
    hL.trans (le_mul_of_one_le_left hL' hv),h.symmetric.smul _,fun ξ => ?_⟩
  have he : quadForm (d • B) ξ = d * quadForm B ξ := by
    simp only [quadForm_eq,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  have hb := h.bounds ξ
  have hq := (mul_nonneg hl.le (sq_nonneg _)).trans hb.1
  rw [← quadForm_eq,he,mul_assoc V]
  exact ⟨hb.1.trans (le_mul_of_one_le_left hq hd.1),
    mul_le_mul hd.2 hb.2 hq (zero_le_one.trans hv)⟩

theorem rotate_identity (a : Fin n → Ambient n) : Annular.rotate a 1 = a := by
  funext i
  simp [Annular.rotate,basis_apply,Matrix.one_apply,ite_smul]

def upperBound (P : Continuation.Bounds) (l L : ℝ) :=
  max 1 (vBound P) * max (Annular.lam P l) (Annular.Lam P L)

theorem upperBound_le (P : Continuation.Bounds) (hl : 0 < l) (L : ℝ) :
    Annular.lam P l ≤ upperBound P l L := by
  have h := Annular.lam_pos P hl
  exact (le_max_left _ _).trans (le_mul_of_one_le_left (h.le.trans (le_max_left _ _))
    (le_max_left _ _))

theorem Diagonal.elliptic (h : Diagonal q a κ) (hd : WeakLimit.StrictData (area n) k φ)
    (hB : BellmanChart.Bounds n k P.ε l L) (hp : Pinched P.ε κ)
    (hc : cosine P ≤ theta q) (hx : ‖q.1‖ ∈ Icc (1/2:ℝ) 2)
    (hr : q.2.2.1 ∈ Icc (2 * P.δ) P.D) :
    IsUniformlyParabolicMatrix (Annular.lam P l) (upperBound P l L) (lin (op k φ) q) := by
  have hg := h.regular
  have hw (i) : speedWeights k κ i ∈ Icc l L := hB.entry _ hp i
  have hs : scale q ∈ Icc (cosine P / 4 / P.D^2) (4 / (2 * P.δ)^2) :=
    Annular.factor_bounds ⟨hc,hg.theta_le⟩ hx hr
  have hA := Annular.lift_coefficients hB.lower hB.upper hg.ray_norm hc h.frame
    (R := 1) (by simp) hw hs
  rw [rotate_identity] at hA
  rw [h.linearization hp.1 hd]
  exact scaled_parabolic hA (Annular.lam_pos _ hB.lower) (le_max_left _ _)
    ⟨(one_le_inv₀ hg.theta_pos).mpr hg.theta_le,
      (inv_anti₀ (cosine_pos _) hc).trans (le_max_right _ _)⟩

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
