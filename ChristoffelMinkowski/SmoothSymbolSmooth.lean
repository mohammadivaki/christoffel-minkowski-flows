module

public import ChristoffelMinkowski.SmoothSymbolJet

/-!
# Smoothness near the compact set of spatial jets

A fixed orthonormal frame can be transported to nearby normals.
The curvature speed has the same value in this local smooth frame.
The two symmetric functions occurring in its quotient stay positive
on an open neighbourhood of every admissible jet.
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

def domain (n k : ℕ) : Set (Jets (n+1)) :=
  {q | valid q ∧ ∃ a : Fin n → Ambient n, Newton.Frame (normal q) a ∧
    0 < matrixPk n (components (form q) a) ∧
    0 < matrixPk (n-k) (components (form q) a)}

def localMatrix (N : Ambient n) (a : Fin n → Ambient n) (p : Jets (n+1)) : Mat n :=
  components (form p) (transport N (normal p) a)

theorem localMatrix_self (ha : Newton.Frame (normal q) a) :
    localMatrix (normal q) a q = components (form q) a := by
  have he : transport (normal q) (normal q) a = a := by
    funext i
    simp [transport,ha.normal]
  rw [localMatrix,he]

theorem transport_near (hq : valid q) (ha : Newton.Frame (normal q) a) :
    ∀ᶠ p in 𝓝 q, valid p ∧ Newton.Frame (normal p) (transport (normal q) (normal p) a) := by
  have hh : ContinuousAt (fun p => 1 + ⟪normal q,normal p⟫) q :=
    continuousAt_const.add (continuousAt_const.inner hq.normal_smooth.continuousAt)
  have he : 1 + ⟪normal q,normal q⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq,hq.normal_norm]
    norm_num
  filter_upwards [(valid_open _).mem_nhds hq,hh.eventually_ne he] with p hp hne
  exact ⟨hp,transport_frame ha (valid.normal_norm hp) hne⟩

attribute [local fun_prop] ContDiffAt.inner

theorem localMatrix_smooth (hq : valid q) (a : Fin n → Ambient n) :
    ContDiffAt ℝ ∞ (localMatrix (normal q) a) q := by
  let b := fun p : Jets (n+1) => transport (normal q) (normal p) a
  have hb (i : Fin n) : ContDiffAt ℝ ∞ (fun p => b p i) q := by
    have hn := hq.normal_smooth
    have he : 1 + ⟪normal q,normal q⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq,hq.normal_norm]
      norm_num
    unfold b transport
    fun_prop (disch := assumption)
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  exact (hq.form_smooth.clm_apply (hb i)).clm_apply (hb j)

theorem domain_open (n k : ℕ) : IsOpen (domain n k) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro q ⟨hq,a,ha,h₁,h₂⟩
  have hm := localMatrix_smooth hq a
  have hs (r : ℕ) : ContinuousAt (fun p => matrixPk r (localMatrix (normal q) a p)) q :=
    (matrixPk_smooth r).continuous.continuousAt.comp hm.continuousAt
  rw [← localMatrix_self ha] at h₁ h₂
  filter_upwards [transport_near hq ha,(hs n).eventually (Ioi_mem_nhds h₁),
    (hs (n-k)).eventually (Ioi_mem_nhds h₂)] with p hp hp₁ hp₂
  exact ⟨hp.1,_,hp.2,hp₁,hp₂⟩

theorem curvature_smooth (hq : q ∈ domain n k) : ContDiffAt ℝ ∞ (curvature k) q := by
  obtain ⟨hq,a,ha,h₁,h₂⟩ := hq
  have hm := localMatrix_smooth hq a
  rw [← localMatrix_self ha] at h₁ h₂
  have h : ContDiffAt ℝ ∞ (matrixSpeed k) (localMatrix (normal q) a q) :=
    ((matrixPk_smooth n).contDiffAt.div (matrixPk_smooth (n-k)).contDiffAt h₂.ne'
      ).rpow_const_of_ne (div_pos h₁ h₂).ne'
  apply (h.comp q hm).congr_of_eventuallyEq
  filter_upwards [transport_near hq ha] with p hp
  exact curvature_in_frame hp.1 hp.2 k

theorem op_smooth (hd : WeakLimit.StrictData (area n) k φ) (hq : q ∈ domain n k) :
    ContDiffAt ℝ ∞ (op k φ) q :=
  (((hq.1.forcing_smooth hd).sub (curvature_smooth hq)).add hq.1.radial_smooth).div
    hq.1.theta_smooth hq.1.theta_pos.ne'

end ChristoffelMinkowski.Continuation.Radial.SmoothSymbol
