module

public import ChristoffelMinkowski.NewtonDensity

/-!
# Smoothness of the density in the uniform norm

We lift the pointwise bilinear operations in the Newton recursion to
continuous functions on the sphere and differentiate that recursion.
-/

@[expose] public section
noncomputable section

open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical.Newton

variable {n : ℕ} {E V W Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def family (f : E → Directions n → V) : Prop :=
  ∃ F : E → C(Directions n, V), ContDiff ℝ ∞ F ∧ ∀ x u, F x u = f x u

namespace family

def bilinearMap (n : ℕ) (B : V →L[ℝ] W →L[ℝ] Z) :
    C(Directions n, V) →L[ℝ] C(Directions n, W) →L[ℝ] C(Directions n, Z) := by
  let L : C(Directions n, V) →ₗ[ℝ] C(Directions n, W) →ₗ[ℝ] C(Directions n, Z) := {
    toFun := fun f => {
      toFun := fun g => ⟨fun u => B (f u) (g u),
        B.continuous₂.comp (f.continuous.prodMk g.continuous)⟩
      map_add' := by intros; ext; simp; rfl
      map_smul' := by intros; ext; simp; rfl }
    map_add' := by intros; ext; simp; rfl
    map_smul' := by intros; ext; simp; rfl }
  apply L.mkContinuous₂ ‖B‖
  intro f g
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro u
  exact (B.le_opNorm₂ (f u) (g u)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm u) (norm_nonneg B))
      (g.norm_coe_le_norm u) (norm_nonneg (g u)) (by positivity))

theorem bilinear (B : V →L[ℝ] W →L[ℝ] Z) {f : E → Directions n → V}
    {g : E → Directions n → W} (hf : family f) (hg : family g) :
    family (fun x u => B (f x u) (g x u)) := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, he'⟩ := hg
  refine ⟨_, ((bilinearMap n B).contDiff.comp hF).clm_apply hG, fun x u => ?_⟩
  change B (F x u) (G x u) = _
  rw [he, he']

theorem fixed {v : Directions n → V} (hv : Continuous v) :
    family (fun _ : E => v) :=
  ⟨fun _ => ⟨v, hv⟩, contDiff_const, fun _ _ => rfl⟩

theorem const (v : V) : family (fun _ : E => fun _ : Directions n => v) :=
  fixed continuous_const

theorem add {f g : E → Directions n → V} (hf : family f) (hg : family g) :
    family (fun x u => f x u + g x u) := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, he'⟩ := hg
  exact ⟨_, hF.add hG, fun x u => congrArg₂ (· + ·) (he x u) (he' x u)⟩

theorem sub {f g : E → Directions n → V} (hf : family f) (hg : family g) :
    family (fun x u => f x u - g x u) := by
  obtain ⟨F, hF, he⟩ := hf
  obtain ⟨G, hG, he'⟩ := hg
  exact ⟨_, hF.sub hG, fun x u => congrArg₂ (· - ·) (he x u) (he' x u)⟩

theorem sum {ι : Type*} [Fintype ι] {f : ι → E → Directions n → V}
    (hf : ∀ i, family (f i)) : family (fun x u => ∑ i, f i x u) := by
  choose F hF he using hf
  refine ⟨fun x => ∑ i, F i x, ContDiff.sum (fun i _ => hF i), fun x u => ?_⟩
  simp [he]

theorem smul {f : E → Directions n → ℝ} {g : E → Directions n → V}
    (hf : family f) (hg : family g) : family (fun x u => f x u • g x u) :=
  bilinear (ContinuousLinearMap.lsmul ℝ ℝ) hf hg

theorem apply {f : E → Directions n → V →L[ℝ] W} {g : E → Directions n → V}
    (hf : family f) (hg : family g) : family (fun x u => f x u (g x u)) :=
  bilinear (ContinuousLinearMap.apply ℝ W) hg hf

theorem inner {f g : E → Directions n → Ambient n} (hf : family f) (hg : family g) :
    family (fun x u => ⟪f x u, g x u⟫) := bilinear (innerSL ℝ) hf hg

theorem proj {f : E → Directions n → Ambient n} (hf : family f) :
    family (fun x u => project u.val (f x u)) := by
  have h : family (fun _ : E => fun u : Directions n => u.val) := fixed continuous_subtypeVal
  exact hf.sub ((h.inner hf).smul h)


theorem raised {f : E → Directions n → Ambient n →L[ℝ] ℝ} (hf : family f) :
    family (fun x u => raise (f x u)) := by
  unfold raise
  apply sum
  intro i
  exact (hf.apply (const _)).smul (const _)

theorem scalar {f : E → Directions n → Ambient n → Ambient n} (k : ℕ)
    (hf : ∀ i, family (fun x u => f x u (axes n i))) :
    family (fun x u => ambientScalar k (f x u)) := by
  simp only [ambientScalar, div_eq_inv_mul]
  apply smul (const _)
  apply sum
  intro i
  exact (hf i).inner (const _)

variable {s : E → Ambient n → ℝ}
    (h₀ : family (fun x (u : Directions n) => s x u.val))
    (h₁ : family (fun x (u : Directions n) => fderiv ℝ (s x) u.val))
    (h₂ : family (fun x (u : Directions n) => fderiv ℝ (fderiv ℝ (s x)) u.val))

include h₀ h₁ h₂

theorem radii {f : E → Directions n → Ambient n} (hf : family f) :
    family (fun x u => ambientR (s x) u.val (f x u)) := by
  have h : family (fun _ : E => fun u : Directions n => u.val) := fixed continuous_subtypeVal
  exact ((h₂.apply hf.proj).raised.add ((h₀.sub (h₁.apply h)).smul hf.proj)).proj

theorem tensor (k : ℕ) {f : E → Directions n → Ambient n} (hf : family f) :
    family (fun x u => ambientTensor (s x) k u.val (f x u)) := by
  induction k generalizing f with
  | zero => exact hf.proj
  | succ k ih =>
    let Y := fun x (u : Directions n) w => ambientTensor (s x) k u.val (ambientR (s x) u.val w)
    have h : family (fun x u => ambientScalar k (Y x u)) :=
      scalar k (fun _ => ih (radii h₀ h₁ h₂ (const _)))
    exact (h.smul hf.proj).sub (ih (radii h₀ h₁ h₂ hf))

theorem density_family (k : ℕ) : family (fun x => density k (s x)) := by
  cases k with
  | zero => exact const 1
  | succ k =>
    let Y := fun x (u : Directions n) w => ambientTensor (s x) k u.val (ambientR (s x) u.val w)
    exact scalar (f := Y) k (fun _ => tensor h₀ h₁ h₂ k (radii h₀ h₁ h₂ (const _)))

end family
end ChristoffelMinkowski.Spherical.Newton
