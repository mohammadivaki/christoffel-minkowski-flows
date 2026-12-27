module

public import ChristoffelMinkowski.AnnulusOperator

/-!
# The hypotheses of the interior estimate for the speed

Pass from (6.2) on a radial chart to the corresponding linear
nondivergence equation on the annulus. Only pointwise choices of
the coefficients occur in the local estimates.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace ChristoffelMinkowski.Parabolic

open Spherical TauCeti.PDE Continuation Continuation.Radial

variable {m n k : ℕ} {S T : Set (E m × ℝ)} {l L U B D t : ℝ} {w : E m → ℝ → ℝ}
  {φ : Ambient n → ℝ} {W : ℝ → Slice n} {J I : Set ℝ} {z : Ambient n}

structure Equation (S : Set (E m × ℝ)) (l L B D U : ℝ) (w : E m → ℝ → ℝ) : Prop where
  smooth : ∀ p ∈ S, ContDiffAt ℝ ∞ w.uncurry p
  bounded : ∀ p ∈ S, |w p.1 p.2| ≤ U
  equation : ∀ p ∈ S, ∃ A b, Coefficients l L B A b ∧ |operator A b w p.1 p.2| ≤ D

theorem Equation.mono (h : Equation S l L B D U w) (hT : T ⊆ S) : Equation T l L B D U w :=
  ⟨fun p hp => h.smooth p (hT hp),fun p hp => h.bounded p (hT hp),
    fun p hp => h.equation p (hT hp)⟩

def speed (k : ℕ) (W : ℝ → Slice n) (z : Ambient n) (x : Ambient n) (t : ℝ) :=
  Speed.U k W z t x

theorem speed_smooth (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t)
    {x : Ambient n} (hx : x ≠ 0) : ContDiffAt ℝ ∞ (speed k W z).uncurry (x,t) :=
  (Speed.smooth_off_zero hkn hw h hx).comp (f := Prod.swap) (x,t)
    (contDiffAt_snd.prodMk contDiffAt_fst)

theorem speed_at (hkn : k ≤ n) (hw : SolvesAt k φ W t) (h : Regular W z t)
    {x : Ambient n} (hx : x ≠ 0) :
    speed k W z x t = speedF k W t (label W z t (directionOf x)) := by
  calc
    _ = Speed.U k W z t (‖x‖ • (directionOf x).val) := by rw [norm_smul_directionOf]; rfl
    _ = _ := (Speed.scale _ _ _ _ _ (norm_pos_iff.mpr hx)).trans (Speed.value hkn hw h _)

theorem speed_operator (hkn : k ≤ n) (hw : ∀ᶠ s in 𝓝 t, SolvesAt k φ W s)
    (h : Regular W z t) (hI : ∀ s ∈ I, Regular W z s)
    {x : Ambient n} (hx : x ≠ 0)
    (J : RoundDerivatives ((graph hI).F k) t (directionOf x)) (c b : Fin n → ℝ) :
    operator (symbol J c ‖x‖) (drift J b ‖x‖) (speed k W z) x t =
      J.dt - (∑ i, c i * J.hess i) - ∑ j, b j * J.grad j := by
  have ht : ∀ᶠ s in 𝓝 t, ∀ y, (graph hI).F k s y = Speed.U k W z s y.val :=
    (hw.and (Speed.nearby hw h)).mono fun _ hs y => (Speed.value hkn hs.1 hs.2 y).symm
  have hr := norm_pos_iff.mpr hx
  have he := lift_operator J c b (Speed.onRays hkn hw.self_of_nhds h) ht
    (fun s => Speed.scale _ _ _ s _ hr) hr
  rw [norm_smul_directionOf] at he
  exact he

theorem speed_equation (hkn : k ≤ n) (hl : 0 < l) (hL : 0 < L)
    (hw : ∀ t ∈ J, ∀ᶠ s in 𝓝 t, SolvesAt k φ W s)
    (h : ∀ t ∈ J, Regular W z t) (hI : ∀ s ∈ I, Regular W z s)
    (hu : ∀ t ∈ J, ∀ y, speedF k W t y ≤ U)
    (he : LinearEquation J l L B D ((graph hI).F k)) :
    Equation (tube n ×ˢ J) (min (l / 4) 1) (max (L * 4) 1)
      (n * (B * 2)) (D * U + D) U (speed k W z) := by
  have hn {x : Ambient n} (hx : x ∈ tube n) : x ≠ 0 :=
    norm_ne_zero_iff.mp ((by norm_num : (0:ℝ) < 1 / 2).trans hx.1).ne'
  have hb (t) (ht : t ∈ J) (y) : |speedF k W t y| ≤ U := by
    have hc (i) := inv_pos.mp (((hw t ht).self_of_nhds.radii y).1 i)
    exact (abs_of_pos (curvatureSpeed_pos k hc)).trans_le (hu t ht y)
  constructor
  · exact fun p hp => speed_smooth hkn (hw _ hp.2).self_of_nhds (h _ hp.2) (hn hp.1)
  · intro p hp
    rw [speed_at hkn (hw _ hp.2).self_of_nhds (h _ hp.2) (hn hp.1)]
    exact hb _ hp.2 _
  · rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain ⟨q,c,b,d₁,d₂,hc,hb',hd,hq,hd₂⟩ := he t ht (directionOf x)
    refine ⟨_,_,coefficients q c b hl hL ⟨hx.1.le,hx.2.le⟩ hc hb',?_⟩
    dsimp only
    rw [speed_operator hkn (hw _ ht) (h _ ht) hI (hn hx)]
    rw [show q.dt - (∑ i, c i * q.hess i) - ∑ j, b j * q.grad j =
      d₁ * (graph hI).F k t (directionOf x) + d₂ by linarith only [hq]]
    refine (abs_add_le _ _).trans (add_le_add ?_ hd₂)
    rw [abs_mul,abs_of_nonneg hd.1]
    exact mul_le_mul hd.2 (hb t ht _) (abs_nonneg _) (hd.1.trans hd.2)

end ChristoffelMinkowski.Parabolic
