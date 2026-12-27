module

public import ChristoffelMinkowski.SchauderGraph

/-!
# Continuation and uniform bounds in Lemmas 6.3 and 6.5

On a half-open interval we estimate the earlier half by compactness
and apply the interior estimate up to each later time. On moving
windows the time discarded at each step is fixed in advance.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology Function InnerProductSpace TauCeti.PDE
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace ChristoffelMinkowski.Continuation.Radial.Expansion

open Spherical SpatialSchauder

variable {n k : ℕ} {W : ℝ → Slice n} {φ : Ambient n → ℝ} {z : Ambient n}
    {I : Set ℝ} {G : Graph W z I} {x y : Ambient n} {t r α B C L M : ℝ}

variable {P : Continuation.Bounds} {K : Set (Fin n → ℝ)}
    {J : Set ℝ} {a s T U ε : ℝ}

theorem finite (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Data k φ P W (Ico 0 T) U) (ha : a ∈ Ioo 0 T)
    (hz : ∀ t ∈ Ico a T, closedBall z (2 * P.δ) ⊆ body (W t))
    (h : ∀ t ∈ Ico a T, Regular W z t) (hj : UniformJets (graph h) (Ico a T) 2 C)
    (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 < B) :
    BellmanChart.Bootstrap k φ (graph h) α B := by
  rintro K hc hp hκ hs h₁ h₂ _ hr ⟨M,hm⟩ m _ _
  let ε := (T-a)/2
  have he : 0 < ε := half_pos (sub_pos.mpr ha.2)
  have he' : a+ε < T := by unfold ε; linarith [ha.2]
  have hi : Ico a T ⊆ Ico 0 T := Ico_subset_Ico_left ha.1.le
  have hw (r) (h : r ∈ Icc a (a+ε)) := d.solves _ (hi ⟨h.1,h.2.trans_lt he'⟩)
  obtain ⟨D,_,hD,_⟩ := compact_jets isCompact_Icc hw P.radius_pos (m+1)
  obtain ⟨R,hR⟩ := interior hk hkn hd P hc hp hα hB.le C M he (m+1)
  have H : Control (graph h) α B C M (mu k φ W) :=
    ⟨radiallyConstant h,hj,hs,h₂,h₁,hr,hm⟩
  refine ⟨max D R,fun t ht u => ?_⟩
  rcases le_total t (a+ε) with h'|h'
  · exact (hD (z,t,u.val) ⟨⟨ht.1,h'⟩,u.prop,hz t ht⟩).trans (le_max_left _ _)
  · have hi' : Ioc a t ⊆ Ico a T := fun _ h => ⟨h.1.le,h.2.trans_lt ht.2⟩
    exact (hR d hi hz hκ h H hi' h' u).trans (le_max_right _ _)

theorem windows (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (d : Data k φ P W (Ici 0) U) (hα : α ∈ Ioo (0:ℝ) 1) (hB : 0 < B) :
    SchauderStep k φ P W U α B := by
  intro K hc hp m hm η hη C
  let M := (integralBound n B + P.M * integralBound n B) / massBound n k φ B
  obtain ⟨D,hD⟩ := interior hk hkn hd P hc hp hα hB.le C M hη (m+1)
  refine ⟨D,?_⟩
  intro a ha z G hz _ hg _ hκ hs h₁ h₂ _ hr hμ s ht hj t h u
  let J := Ico s (a+P.duration)
  have hi : J ⊆ window P a := Ico_subset_Ico_left ht
  have h₀ : 0 ≤ s := (show 0 ≤ start P a by
    unfold start; split <;> linarith [P.duration_pos]).trans ht
  have hi' : J ⊆ Ici 0 := fun _ hr => h₀.trans hr.1
  have h' (r) (hr : r ∈ J) := regular_of_ball (d.solves r (hi' hr)) P.radius_pos (hz r (hi hr))
  have hh := canonical_control hi h' hg (C := C) (fun j hj' => hj j (hj'.trans hm))
    hs h₁ h₂ hr hμ
  have hij : Ioc s t ⊆ J := fun _ h' => ⟨h'.1.le,h'.2.trans_lt h.2⟩
  have he : t ∈ J := ⟨(lt_add_of_pos_right _ hη).le.trans h.1,h.2⟩
  rw [canonical_jet hg (hi he) (h' t he)]
  exact hD d hi' (fun r hr => hz r (hi hr)) (fun r hr => hκ r (hi hr)) h' hh hij h.1 u

end ChristoffelMinkowski.Continuation.Radial.Expansion
