module

public import ChristoffelMinkowski.CabreSupported

/-!
# Lemma 6.2(i)

Apply the spatial estimate for (6.4) to the homogeneous extension of
−ρ on the ball of radius 1/8 around each unit vector. For directions
farther apart we use only the order two bound on ρ.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff Matrix

namespace ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular

open Spherical Pinching TauCeti.PDE ChristoffelMinkowski.Parabolic
open RadialSlice FirstOrder

variable {n k : ℕ} {φ : Ambient n → ℝ} {W : ℝ → Slice n} {t : ℝ} {z : Ambient n}
    {u y : Directions n} {p q v X N : Ambient n} {P : Continuation.Bounds}
    {a b : Fin n → Ambient n} {I : Set ℝ} {l L U B C K H β : ℝ}


variable {A J D α : ℝ}

theorem close (g : Geometry k φ P W z t) (ha : Newton.Frame y.val a)
    (hk : 0 < k) (hkn : k ≤ n) (hB : Bounds n k P.ε l L)
    (hC : 0 ≤ C) (hj : ∀ u, dataAt (radius W z t) u ∈ Shape.jetSet n P C)
    (hJ : 0 ≤ J) (hs : coordsBound W z t J)
    (hA : 0 ≤ A) (he : Evaluation n P C A)
    (hf : ∀ u v, dist (speedF k W t (label W z t u)) (speedF k W t (label W z t v))
      ≤ H * dist u v ^ β) (hH : 0 ≤ H) (hβ : β ∈ Ioo (0:ℝ) 1)
    (hest : ∀ {x : Ambient n} {w : Ambient n → ℝ},
      Cabre.Supported (closedBall x (1/8)) (lam P l) (max (lam P l) (Lam P L))
        (modulus n L A J H β C) β w →
      Cabre.Bounded (closedBall x (1/8)) (4*C) w → ∀ v ∈ closedBall x (1/8),
        ‖fderiv ℝ (fderiv ℝ w) v - fderiv ℝ (fderiv ℝ w) x‖ ≤ D * dist v x ^ α)
    (hu : dist u y ≤ 1/8) :
    dist (iteratedFDeriv ℝ 2 (radius W z t) u.val) (iteratedFDeriv ℝ 2 (radius W z t) y.val)
      ≤ D * dist u y ^ α := by
  have hw := supported hk hkn hB g ha hC hj hJ hs hA he hf hH hβ
  have hh := hest hw (bounded g hj y) u.val (mem_closedBall.mpr hu)
  rw [second_neg,second_neg,neg_sub_neg] at hh
  rw [dist_comm,Cabre.iterated_dist]
  exact hh

theorem estimate (hk : 0 < k) (hkn : k ≤ n) (P : Continuation.Bounds) (hβ : β ∈ Ioo (0:ℝ) 1) :
    ∃ α ∈ Ioo (0:ℝ) 1, α ≤ β ∧
    ∀ C H : ℝ, 0 ≤ H → ∃ D : ℝ, 0 ≤ D ∧
    ∀ {φ : Ambient n → ℝ} {W : ℝ → Slice n} {I : Set ℝ} {z : Ambient n},
      ∀ h : ∀ t ∈ I, Regular W z t, (∀ t ∈ I, Geometry k φ P W z t) →
      UniformJets (graph h) I 2 C → Spatial I β H ((graph h).F k) →
      Spatial I α D ((graph h).jet 2) := by
  obtain ⟨l,L,hB⟩ := exists_bounds hk hkn P.eps_pos
  obtain ⟨α,hα,hα',hest⟩ := Cabre.estimate (Nat.succ_pos n) (lam_pos P hB.lower)
    (le_max_left _ (Lam P L)) hβ.1
  obtain ⟨e,he⟩ := exists_basis n
  refine ⟨α,hα,hα',?_⟩
  intro C H hH
  let C₀ := max 0 C
  have hC : 0 ≤ C₀ := le_max_left _ _
  obtain ⟨J,hJ,hj⟩ := spatial_lipschitz n C₀
  obtain ⟨A,hA,hE⟩ := evaluation n P C₀
  have hm := modulus_nonneg (β := β) (J := J) n hB.upper hA hH hC
  obtain ⟨D,hD,hd⟩ := hest (1/8) (by norm_num) (4*C₀) (by positivity) _ hm
  let S := max D (2*C₀/(1/8:ℝ)^α)
  refine ⟨S,hD.trans (le_max_left _ _),?_⟩
  intro φ W I z h g hs hf t ht u y
  have hc : UniformJets (graph h) I 2 C₀ :=
    fun j hj t ht v => (hs j hj t ht v).trans (le_max_right _ _)
  rcases le_total (dist u y) (1/8) with hnear | hfar
  · have hr : (graph h).radiiBound P.δ P.D := fun s hv => (g s hv).radii
    have hu : ∀ v, dataAt (radius W z t) v ∈ Shape.jetSet n P C₀ := dataAt_mem h ht hr hc
    have hl : coordsBound W z t J := hj _ (h t ht).spatial (fun j hv => hc j hv t ht)
    exact (close (g t ht) (he y) hk hkn hB hC hu hJ hl hA hE (hf t ht) hH hβ hd hnear).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  · have h₀ : 0 ≤ S := hD.trans (le_max_left _ _)
    have h₁ : 2*C₀ ≤ S*(1/8:ℝ)^α :=
      (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
    have h₂ : ‖(graph h).jet 2 t u‖ + ‖(graph h).jet 2 t y‖ ≤ 2*C₀ := by
      rw [two_mul]
      exact add_le_add (hc 2 le_rfl t ht u) (hc 2 le_rfl t ht y)
    exact (dist_le_norm_add_norm _ _).trans (h₂.trans (h₁.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hfar hα.1.le) h₀)))

end ChristoffelMinkowski.Continuation.Radial.BellmanChart.Annular
