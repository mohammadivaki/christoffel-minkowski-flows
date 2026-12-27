module

public import ChristoffelMinkowski.SchauderRays
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep

/-!
# Hölder continuity of the arguments of the radial equation

We combine the three estimates in Lemma 6.2 with the estimates of
the radius and multiplier. For points at parabolic distance at least
one we use compactness of the range of the two-jet.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Function InnerProductSpace TauCeti.PDE
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.Expansion

open Spherical SpatialSchauder

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n}
    {I : Set ℝ} {G : Graph W z I} {x y : Ambient n} {t r α B C L M : ℝ}

structure Control (G : Graph W z I) (α B C M : ℝ) (μ : ℝ → ℝ) : Prop where
  constant : G.RadiallyConstant
  uniform : UniformJets G I 2 C
  spatial : Spatial I α B (G.jet 2)
  temporal : Temporal I (α/2) B (G.jet 2)
  first : Temporal I ((1+α)/2) B (G.jet 1)
  radius : Temporal I (α/2) B (fun t (v : Directions n) => G.ρ t v.val)
  multiplier : Temporal I (α/2) M (fun t (_ : Directions n) => μ t)

variable {μ : ℝ → ℝ} {d : ℝ}

theorem powers (hα : α ∈ Ioo (0:ℝ) 1) (h : Real.sqrt |t-r| ≤ d) (hd : d ≤ 1) :
    |t-r| ^ (α/2) ≤ d ^ α ∧ |t-r| ^ ((1+α)/2) ≤ d ^ α := by
  have hp := Real.sqrt_nonneg |t-r|
  have h₀ := hp.trans h
  have hh (β : ℝ) : |t-r| ^ (β/2) = Real.sqrt |t-r| ^ β := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (abs_nonneg _),show (1/2:ℝ)*β = β/2 by ring]
  rw [hh,hh]
  exact ⟨Real.rpow_le_rpow hp h hα.1.le, (Real.rpow_le_rpow hp h
    (by linarith [hα.1] : 0 ≤ 1 + α)).trans
      (Real.rpow_le_rpow_of_exponent_ge' h₀ hd hα.1.le (by linarith))⟩

theorem Control.time (H : Control G α B C M μ) (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (ht : t ∈ I) (hr : r ∈ I) (h : Real.sqrt |t-r| ≤ d) (hd : d ≤ 1) (u : Directions n) :
    dist (dataAt (G.ρ t) u) (dataAt (G.ρ r) u) ≤ (3 * B) * d ^ α := by
  have ⟨h₁,h₂⟩ := powers hα h hd
  refine (dist_dataAt _ _ _).trans ?_
  have h₃ := (H.radius _ ht _ hr u).trans (mul_le_mul_of_nonneg_left h₁ hB)
  have h₄ := (H.first _ ht _ hr u).trans (mul_le_mul_of_nonneg_left h₂ hB)
  have h₅ := (H.temporal _ ht _ hr u).trans (mul_le_mul_of_nonneg_left h₁ hB)
  exact (add_le_add (add_le_add h₃ h₄) h₅).trans_eq (by ring)

def SpatialConstant (n : ℕ) (C L : ℝ) :=
  ∀ f : Ambient n → ℝ, Newton.Smooth f →
    (∀ j ≤ 2, ∀ u : Directions n, ‖iteratedFDeriv ℝ j f u.val‖ ≤ C) →
    ∀ u v : Directions n, dist (FirstOrder.coords f u.val) (FirstOrder.coords f v.val) ≤
      L * dist u v

theorem Control.space (H : Control G α B C M μ) (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hl : SpatialConstant n C L)
    (ht : t ∈ I) (u v : Directions n) (hu : dist u v ≤ 4 * d) (hd : d ≤ 1) :
    dist (dataAt (G.ρ t) u) (dataAt (G.ρ t) v) ≤ max (4*L) (B * 4 ^ α) * d ^ α := by
  have hn : 0 ≤ d := by linarith [dist_nonneg (x := u) (y := v)]
  have he : d ≤ d ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hn hd hα.1.le hα.2.le
  have h₁ := hl (G.ρ t) (G.smooth t ht) (fun j hj => H.uniform j hj t ht) u v
  rw [dataAt,dataAt,Prod.dist_eq]
  refine max_le ?_ ?_
  · calc
      _ ≤ L * dist u v := h₁
      _ ≤ L * (4 * d) := by gcongr
      _ = 4 * L * d := by ring
      _ ≤ _ := mul_le_mul (le_max_left _ _) he hn (by positivity)
  · dsimp only
    rw [dist_eq_norm (E := Ambient n →L[ℝ] Ambient n →L[ℝ] ℝ),← AndrewsTime.dist_second]
    calc
      _ ≤ B * dist u v ^ α := H.spatial t ht u v
      _ ≤ B * (4 * d) ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hu hα.1.le) hB
      _ = B * 4 ^ α * d ^ α := by rw [Real.mul_rpow (by norm_num) hn,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem Control.parts (H : Control G α B C M μ) (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hl : SpatialConstant n C L) (ht : t ∈ I) (hr : r ∈ I)
    (hx : x ∈ tube n) (h : dist x y ≤ d) (h' : Real.sqrt |t-r| ≤ d) (hd : d ≤ 1) :
    dist (‖x‖,dataAt (G.ρ t) (directionOf x)) (‖y‖,dataAt (G.ρ r) (directionOf y)) ≤
      max 1 (max (4*L) (B * 4 ^ α) + 3*B) * d ^ α := by
  rw [Prod.dist_eq]
  have hn := dist_nonneg.trans h
  refine max_le ?_ ?_
  · have he : d ≤ d ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hn hd hα.1.le hα.2.le
    exact ((dist_norm_norm_le _ _).trans h).trans (he.trans
      (le_mul_of_one_le_left (by positivity) (le_max_left _ _)))
  · have hu := (directions hx y).trans (mul_le_mul_of_nonneg_left h (by norm_num))
    refine (dist_triangle _ (dataAt (G.ρ t) (directionOf y)) _).trans
      ((add_le_add (H.space hα hB hL hl ht _ _ hu hd) (H.time hα hB ht hr h' hd _)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The Hölder constant on an arbitrary subinterval depends only on the
given bounds, the dimension and the compact range of the equation. -/
theorem control {K : Set (Jets (n+1))} (hc : IsCompact K)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 ≤ B) (C M : ℝ) :
    ∃ D : ℝ, ∀ {W : ℝ → Slice n} {z : Ambient n} {I J : Set ℝ} {μ : ℝ → ℝ} {G : Graph W z I},
      Control G α B C M μ → J ⊆ I →
      (∀ p ∈ tube n ×ˢ J, variableJet μ (fun x t => G.ρ t x) p ∈ K) →
      JetControl K α D (tube n ×ˢ J) (fun x t => G.ρ t x) μ := by
  obtain ⟨N,hN⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨L,hL,hl⟩ := FirstOrder.spatial_lipschitz n C
  obtain ⟨R,hR,he⟩ := lipschitz n C
  let A := max 1 (max (4*L) (B * 4 ^ α) + 3*B)
  let D := max 1 (max (max 0 M) (R*A))
  refine ⟨max D (N+N),?_⟩
  intro W z I J μ G H hi hk
  refine ⟨hk,?_⟩
  rintro ⟨x,t⟩ hx ⟨y,r⟩ hy
  let d := parabolicDist (x,t) (y,r)
  have ht := hi hx.2
  have hr := hi hy.2
  have hn : 0 ≤ d := parabolicDist_nonneg _ _
  have hn' : 0 ≤ d ^ α := Real.rpow_nonneg hn _
  rw [← dist_eq_norm]
  rcases le_total d 1 with hd | hd
  · have hs : dist x y ≤ d := by
      rw [dist_eq_norm]; unfold d; rw [parabolicDist_def]
      exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hτ : Real.sqrt |t-r| ≤ d := by
      unfold d; rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    have h₀ : d ≤ d ^ α := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hn hd hα.1.le hα.2.le
    have hh := H.parts hα hB hL hl ht hr hx.1 hs hτ hd
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left D (N+N)) hn')
    rw [variableJet_eq H.constant ht hx.1,variableJet_eq H.constant hr hy.1]
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨hs.trans (h₀.trans (le_mul_of_one_le_left hn' (le_max_left _ _))),?_⟩
    dsimp only
    rw [Prod.dist_eq,max_le_iff]
    refine ⟨?_,?_⟩
    · have hμ := H.multiplier t ht r hr (directionOf x)
      exact hμ.trans (mul_le_mul
        ((le_max_right 0 M).trans ((le_max_left _ _).trans (le_max_right _ _)))
        (powers hα hτ hd).1 (by positivity) (zero_le_one.trans (le_max_left _ _)))
    · have he' := he _ (mem_domain H.uniform ht hx.1) _ (mem_domain H.uniform hr hy.1)
      refine he'.trans ((mul_le_mul_of_nonneg_left hh hR).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hn'
  · have h₁ := (dist_le_norm_add_norm _ _).trans (add_le_add (hN _ (hk _ hx)) (hN _ (hk _ hy)))
    exact h₁.trans ((le_max_right D (N+N)).trans
      (le_mul_of_one_le_right (zero_le_one.trans ((le_max_left _ _).trans (le_max_left _ _)))
      (Real.one_le_rpow hd hα.1.le)))

end ChristoffelMinkowski.Continuation.Radial.Expansion
