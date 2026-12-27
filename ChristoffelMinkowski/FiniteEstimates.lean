module

public import ChristoffelMinkowski.Patching
public import ChristoffelMinkowski.InteriorBall
public import ChristoffelMinkowski.Recip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Curvature bounds before a possible finite singular time

The hypotheses here concern the pinching and size estimates of Sections 3
and 4, and differentiation in principal directions. We first keep the same
center for a uniform time by Lemma 5.1. On these intervals we use the
quotient in Lemma 5.2. Lemma 5.3 then confines the principal curvatures to a
compact subset of the positive cone when the time interval is bounded.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace
namespace ChristoffelMinkowski.Continuation
open Spherical Curvature Evolution Pinching

variable {n k : ℕ} {φ : Ambient n → ℝ} {a t T : ℝ} {W : ℝ → Slice n}

def speedF (k : ℕ) (W : ℝ → Slice n) (t : ℝ) (y : Directions n) : ℝ :=
  curvatureSpeed k ((W t).κ y)

def body (Z : Slice n) : Set (Ambient n) :=
  {z | ∀ u : Directions n, ⟪z, u.val⟫ ≤ Embedding.support Z.X u}

def height (W : ℝ → Slice n) (z : Ambient n) (t : ℝ) (y : Directions n) : ℝ :=
  ⟪(W t).X y - z, ((W t).ν y).val⟫

theorem height_lower {z : Ambient n} {r : ℝ} (hw : SolvesAt k φ W t) (hr : 0 ≤ r)
    (hin : closedBall z r ⊆ body (W t)) (y : Directions n) : r ≤ height W z t y := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hh := (closedBall_iff (s := Embedding.support (W t).X) hr
    (fun _ => Iff.rfl)).mp hin ((W t).ν y)
  have he : Embedding.support (W t).X ((W t).ν y) = ⟪(W t).X y, ((W t).ν y).val⟫ := by
    refine (Embedding.support_max _ _).unique ⟨mem_range_self y, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact hw.outward.supporting y x
  rwa [height, inner_sub_left, ← he]

/-- The constants ε, δ, D and M come from pinching, inradius, diameter
and multiplier bounds. G and H bound the first derivative and the
spherical Hessian plus the metric term of the fixed anisotropy. -/
structure Bounds where
  ε : ℝ
  δ : ℝ
  D : ℝ
  M : ℝ
  G : ℝ
  H : ℝ
  eps_pos : 0 < ε
  radius_pos : 0 < δ
  diameter_pos : 0 < D
  multiplier_nonneg : 0 ≤ M
  grad_nonneg : 0 ≤ G
  hess_nonneg : 0 ≤ H

def Bounds.duration (P : Bounds) := 6 * P.δ ^ 2 / P.ε⁻¹

theorem Bounds.duration_pos (P : Bounds) : 0 < P.duration :=
  div_pos (mul_pos (by norm_num) (pow_pos P.radius_pos _)) (inv_pos.mpr P.eps_pos)

def Bounds.quadratic (P : Bounds) (n k : ℕ) :=
  2 + 2 * P.M * (n * (P.D * P.G) * (P.ε * (n.choose k : ℝ) ^ (-(1 : ℝ) / k))⁻¹)

variable {P : Bounds} {y : Directions n}

/-- Spatial and temporal differentiation at one point of the moving
hypersurface. The last two curves realize the principal components of
the second fundamental form and of the two scalar Hessians. -/
structure PointData (k : ℕ) (P : Bounds) (W : ℝ → Slice n) (t : ℝ) (y : Directions n)
    extends ReciprocalData (Ambient n) n k P.ε P.M P.H (speedF k W) t y where
  curvatures : A.κ = (W t).κ y
  normal : ((W t).ν y).val = N.ν
  position_time : HasDerivAt (fun r => (W r).X y) ((A.μ * A.f - A.F) • N.ν) t
  normal_time : HasDerivAt (fun r => ((W r).ν y).val)
    (-(∑ m, N.gradSpeed m • N.e m)) t
  f_nonneg : 0 ≤ A.f
  anisotropy_nonneg : ∀ i, 0 ≤ A.f + A.q i
  grad_bound : ∀ i, |N.grad i| ≤ P.G
  geodesic : ∀ i, ∃ (c : ℝ → Directions n) (v : ℝ → Ambient n), c 0 = y ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => (W t).X (c s)) (v r) r) ∧ v 0 = N.e i ∧
    HasDerivAt v ((-A.κ i) • N.ν) 0
  paired : ∀ z : Ambient n, ∀ i, ∃ (c : ℝ → Directions n) (dU dQ : ℝ → ℝ), c 0 = y ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => speedF k W t (c s)) (dU r) r) ∧
    (∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun s => height W z t (c s)) (dQ r) r) ∧
    dU 0 = gradF A i ∧ dQ 0 = A.κ i * ⟪(W t).X y - z, N.e i⟫ ∧
    HasDerivAt dU (B i i) 0 ∧ HasDerivAt dQ (N.supportHessian ((W t).X y - z) i i) 0

namespace PointData
variable (p : PointData k P W t y)
include p

theorem distance_test (z : Ambient n)
    (hm : IsMinOn (fun x => dist ((W t).X x) z ^ 2) univ y) (i : Fin n) :
    p.A.κ i * height W z t y ≤ 1 := by
  obtain ⟨c, v, hc, hv, he, hdd⟩ := p.geodesic i
  let Z := fun r => (W t).X (c r) - z
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt Z (v r) r := by
    filter_upwards [hv] with r hr
    exact hr.sub_const z
  have hmin (r : ℝ) : ⟪Z 0, Z 0⟫ ≤ ⟪Z r, Z r⟫ := by
    simpa only [real_inner_self_eq_norm_sq, Z, hc, dist_eq_norm] using!
      (show dist ((W t).X y) z ^ 2 ≤ dist ((W t).X (c r)) z ^ 2 from hm (mem_univ _))
  have hs := WeakLimit.second_nonneg hmin
    (d := fun r => ⟪Z r, v r⟫ + ⟪v r, Z r⟫)
    (by filter_upwards [hd] with r hr; exact hr.inner ℝ hr)
    ((hd.self_of_nhds.inner ℝ hdd).add (hdd.inner ℝ hd.self_of_nhds))
  simp only [Z, hc, he, p.N.orthogonal, ite_true, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm p.N.ν] at hs
  rw [height, p.normal, real_inner_comm p.N.ν]
  linarith only [hs]

theorem distance_rate (hk : 0 < k) (hkn : k ≤ n) (z : Ambient n)
    (hs : 0 ≤ height W z t y)
    (hm : IsMinOn (fun x => dist ((W t).X x) z ^ 2) univ y) :
    ∃ d, HasDerivAt (fun r => dist ((W r).X y) z ^ 2) d t ∧ -(2 * P.ε⁻¹) ≤ d := by
  have hd := p.position_time.sub_const z
  refine ⟨2 * (p.A.μ * p.A.f - p.A.F) * height W z t y, ?_, ?_⟩
  · have hh := hd.inner ℝ hd
    simp only [real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm p.N.ν] at hh
    simp only [height, p.normal, dist_eq_norm, real_inner_comm p.N.ν]
    exact hh.congr_deriv (by ring)
  · apply distance_rate_of_pinching hk hkn p.positive P.eps_pos p.pinching
      p.multiplier_nonneg p.f_nonneg hs
    have hu : p.A.F * height W z t y ≤ fderiv ℝ (curvatureSpeed k) p.A.κ 1 := by
      have he := euler_of_curvatureSpeed p.A hk hkn p.positive p.speed p.linearization
      unfold Euler at he
      rw [← he, Finset.sum_mul]
      have hsum : (∑ i, Pi.single i 1 : Fin n → ℝ) = 1 := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => arg 2; rw [← hsum]
      rw [map_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← p.linearization, mul_assoc]
      exact mul_le_of_le_one_right (elliptic_diagonal hkn p.positive p.linearization i)
        (p.distance_test z hm i)
    linarith only [hu]

end PointData

/-- Bounds and geometric identities on an interval of existence. -/
structure Geometry (k : ℕ) (P : Bounds) (W : ℝ → Slice n) (T : ℝ) : Prop where
  frontier : ∀ t ∈ Ico 0 T, range (W t).X = frontier (body (W t))
  support : ContinuousOn (fun p : ℝ × Directions n => Embedding.support (W p.1).X p.2)
    (Ico 0 T ×ˢ univ)
  inradius : ∀ t ∈ Ico 0 T, ∃ z, closedBall z (4 * P.δ) ⊆ body (W t)
  diameter : ∀ t ∈ Ico 0 T, ∀ z ∈ body (W t), ∀ y, ‖(W t).X y - z‖ ≤ P.D
  continuous : ContinuousOn (fun p : ℝ × Directions n => speedF k W p.1 p.2) (Ico 0 T ×ˢ univ)
  normals : ContinuousOn (fun p : ℝ × Directions n => ((W p.1).ν p.2).val)
    (Ico 0 T ×ˢ univ)
  pinching : ∀ t ∈ Ico 0 T, ∀ y i, P.ε * (∑ j, (W t).κ y j) ≤ (W t).κ y i
  point : ∀ t ∈ Ioo 0 T, ∀ y, Nonempty (PointData k P W t y)

namespace Geometry

variable (g : Geometry k P W T) (hw : SolvesOn k φ W 0 T)
    (hk : 0 < k) (hkn : k ≤ n)

include hw in
theorem position_continuous : ContinuousOn (fun p : ℝ × Directions n => (W p.1).X p.2)
    (Ico 0 T ×ˢ univ) :=
  fun p hp => ((hw p.1 hp.1).regular.position p.2).continuousWithinAt

include g hw hk hkn

/-- Lemma 5.1 for any admissible radius and center. -/
theorem interior_ball (ha : a ∈ Ico 0 T) {δ : ℝ} (hδ : 0 < δ) {z : Ambient n}
    (hz : closedBall z (4 * δ) ⊆ body (W a)) :
    ∀ t ∈ Ico a (min (a + 6 * δ^2 / P.ε⁻¹) T), closedBall z (2 * δ) ⊆ body (W t) := by
  have hsub : Ico a T ⊆ Ico 0 T := Ico_subset_Ico_left ha.1
  refine (lemma_5_1 (K := fun r => body (W r)) (x := fun r => (W r).X)
    (s := fun r => Embedding.support (W r).X)
    hδ (inv_pos.mpr P.eps_pos) (fun _ _ _ => Iff.rfl)
    (g.support.mono (prod_mono hsub Subset.rfl)) (fun r hr => g.frontier r (hsub hr))
    ((position_continuous hw).mono (prod_mono hsub Subset.rfl)) hz ?_).2
  intro t ht hmem y hy
  obtain ⟨p⟩ := g.point t ⟨ha.1.trans_lt ht.1, ht.2⟩ y
  have hb : closedBall z 0 ⊆ body (W t) := by simpa using hmem
  exact p.distance_rate hk hkn z
    (height_lower (hw t (hsub ⟨ht.1.le, ht.2⟩)) le_rfl hb y) hy

theorem interior_center (ha : a ∈ Ico 0 T) :
    ∃ z, ∀ t ∈ Ico a (min (a + P.duration) T), closedBall z (2 * P.δ) ⊆ body (W t) := by
  obtain ⟨z, hz⟩ := g.inradius a ha
  exact ⟨z,g.interior_ball hw hk hkn ha P.radius_pos hz⟩

theorem quotient_window {b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hstep : b - a ≤ P.duration / 2) :
    ∃ s : ℝ → Directions n → ℝ,
      (∀ r ∈ Icc a b, ∀ y, s r y - P.δ ∈ Icc P.δ P.D) ∧
      CubicEstimate (fun r y => speedF k W r y / (s r y - P.δ)) a b (P.δ^2 * P.ε)
        (P.quadratic n k) := by
  obtain ⟨z, hz⟩ := g.interior_center hw hk hkn ⟨ha, hab.trans_lt hb⟩
  have hsub : Icc a b ⊆ Ico 0 T := fun _ h => ⟨ha.trans h.1, h.2.trans_lt hb⟩
  have hin (r) (hr : r ∈ Icc a b) : closedBall z (2 * P.δ) ⊆ body (W r) :=
    hz r ⟨hr.1, lt_min (by linarith only [hr.2, hstep, P.duration_pos]) (hsub hr).2⟩
  have hD (r) (hr : r ∈ Icc a b) :=
    g.diameter r (hsub hr) z (hin r hr (mem_closedBall_self
      (mul_pos zero_lt_two P.radius_pos).le))
  have hl (r) (hr : r ∈ Icc a b) := height_lower (hw r (hsub hr))
    (mul_pos zero_lt_two P.radius_pos).le (hin r hr)
  have hlo (r) (hr : r ∈ Icc a b) (y) : P.δ ≤ height W z r y - P.δ :=
    by linarith only [hl r hr y]
  refine ⟨height W z, fun r hr y => ⟨hlo r hr y, ?_⟩, ?_, ?_⟩
  · have hi := real_inner_le_norm ((W r).X y - z) ((W r).ν y).val
    rw [norm_eq_of_mem_sphere, mul_one] at hi
    exact (sub_le_self _ P.radius_pos.le).trans (hi.trans (hD r hr y))
  · have hs : ContinuousOn (fun p : ℝ × Directions n => height W z p.1 p.2)
        (Ico 0 T ×ˢ univ) :=
      ((position_continuous hw).sub continuousOn_const).inner g.normals
    exact (g.continuous.mono (prod_mono hsub Subset.rfl)).div
      ((hs.sub continuousOn_const).mono (prod_mono hsub Subset.rfl))
      (fun p hp => (P.radius_pos.trans_le (hlo p.1 hp.1 p.2)).ne')
  · intro r hr y hy
    have hr' : r ∈ Icc a b := ⟨hr.1.le, hr.2⟩
    obtain ⟨p⟩ := g.point r ⟨ha.trans_lt hr.1, hr.2.trans_lt hb⟩ y
    have he (i : Fin n) : ‖p.N.e i‖ = 1 := by
      have h := p.N.orthogonal i i
      rw [real_inner_self_eq_norm_sq, ite_eq_left rfl] at h
      nlinarith [norm_nonneg (p.N.e i)]
    refine quotient_from_evolution (x := fun s => (W s).X y - z)
      (ν := fun s => ((W s).ν y).val) p.N p.C hk hkn p.positive P.eps_pos
      p.pinching p.speed p.linearization p.multiplier_nonneg p.multiplier_bound
      p.f_nonneg p.anisotropy_nonneg P.radius_pos (hl r hr' y)
      P.diameter_pos.le P.grad_nonneg ?_ p.grad_bound p.variation p.hessian
      p.normal (p.position_time.sub_const z) p.normal_time p.time p.value ?_
    · intro i
      exact (abs_real_inner_le_norm _ _).trans (by rw [he, mul_one]; exact hD r hr' y)
    · intro i
      obtain ⟨c, dU, dQ, hc, hU, hQ, hdU, hdQ, hddU, hddQ⟩ := p.paired z i
      refine ⟨fun s => speedF k W r (c s), fun s => height W z r (c s) - P.δ,
        dU, dQ, fun s => P.radius_pos.trans_le (hlo r hr' _), ?_, ?_, ?_, hU, ?_,
        hdU, hdQ, hddU, hddQ⟩
      · simp only [hc, p.value]
      · simp only [hc, height]
      · intro s
        simp only [hc]
        exact hy (mem_univ (c s))
      · filter_upwards [hQ] with s h
        exact h.sub_const _

/-- The constant in Lemma 5.2 is independent of the endpoint T. -/
theorem upper_bound {B : ℝ} (h₀ : ∀ y, speedF k W 0 y ≤ B) :
    let c := P.δ ^ 2 * P.ε
    let C := P.quadratic n k
    ∀ t ∈ Ico 0 T, ∀ y, speedF k W t y ≤
      max (max (B / P.δ) (C / c)) (max (1 / (P.duration / 2)) ((C + 1) / c)) * P.D := by
  intro c C
  exact speed_upper (half_pos P.duration_pos) P.radius_pos
    (mul_pos (pow_pos P.radius_pos 2) P.eps_pos)
    (fun t ht y => curvatureSpeed_pos k (fun i => inv_pos.mp (((hw t ht).radii y).1 i)))
    h₀ (fun _ _ => g.quotient_window hw hk hkn)

set_option maxHeartbeats 800000 in
/-- Compactness in the positive cone may depend on the finite time T. -/
theorem curvature_bounds (hT : 0 < T) :
    ∃ U c : ℝ, 0 < c ∧ (∀ t ∈ Ico 0 T, ∀ y, speedF k W t y ∈ Icc c U) ∧
      ∃ K : Set (Fin n → ℝ), IsCompact K ∧ (∀ v ∈ K, ∀ i, 0 < v i) ∧
        ∀ t ∈ Ico 0 T, ∀ y, (W t).κ y ∈ K := by
  have : Nonempty (Directions n) := directions_nonempty _
  have hinit : ContinuousOn (fun x => speedF k W 0 x) univ :=
    g.continuous.comp (f := fun x : Directions n => ((0 : ℝ), x))
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x _ => ⟨⟨le_rfl, hT⟩, mem_univ x⟩)
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hinit
  have hu := g.upper_bound hw hk hkn (B := speedF k W 0 y) (fun z => hy (mem_univ z))
  obtain ⟨c, hc, hl, hK⟩ := finite_time_curvatures (V := Ambient n)
    (κ := fun r => (W r).κ) hk hkn P.eps_pos P.hess_nonneg P.multiplier_nonneg
    hT g.continuous hu
    (fun t ht u i => inv_pos.mp (((hw t ht).radii u).1 i)) g.pinching
    (fun _ _ _ => rfl) (fun t ht z _ => (g.point t ht z).map PointData.toReciprocalData)
  exact ⟨_, c, hc, fun t ht z => ⟨hl t ht z, hu t ht z⟩, hK⟩

end Geometry
end ChristoffelMinkowski.Continuation
