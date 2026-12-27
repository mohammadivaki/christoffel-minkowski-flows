module

public import ChristoffelMinkowski.CompactOrbit

/-!
# The limit in Section 6 in terms of the moving hypersurfaces

All support functions in the conclusion are real functions on the
sphere with smooth ambient extensions. The scale of the limiting
hypersurface is recorded before and after the final dilation.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Metric Topology
open scoped RealInnerProductSpace ContDiff
namespace ChristoffelMinkowski.Spherical
open Approximation Continuation

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ambient n → ℝ} {W : ℝ → Slice n} {A : SupportSpace E n k}

/-- The smooth convergence in the inverse Gauss parametrization and (6.6). -/
def Converges (k : ℕ) (φ : Ambient n → ℝ) (W : ℝ → Slice n) : Prop :=
  ∃ (B : ℝ → WeakLimit.Support (Ambient n) n) (D : WeakLimit.Support (Ambient n) n),
    (∀ t, 0 ≤ t → (B t).Strict ∧
      range (fun y => (W t).X y - centroid (body (Embedding.support (W t).X))) =
        range (fun u : Directions n => (B t).gauss u.val)) ∧
    D.Strict ∧ centroid (body (fun u : Directions n => D.s u.val)) = 0 ∧
    (∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (B t).gauss)
      (iteratedFDeriv ℝ m D.gauss) atTop (sphere (0 : Ambient n) 1)) ∧
    ∃ γ : ℝ, 0 < γ ∧
      γ = pairing (area n) (Embedding.support (W 0).X) (W 0).p /
        pairing (area n) (fun u => D.s u.val) (fun u => φ u.val) ∧
      Prescribed k (fun u => D.s u.val) (fun u => γ * φ u.val) ∧
      Prescribed k (fun u => γ ^ (-(1 : ℝ) / k) * D.s u.val) (fun u => φ u.val)

/-- The compactness and uniqueness arguments at the end of Section 6. -/
theorem SupportPath.converges (F : SupportPath A W)
    (hk : 0 < k) (hkn : k ≤ n) (hd : WeakLimit.StrictData (area n) k φ)
    (hw : ∀ t, 0 ≤ t → SolvesAt k φ W t) (H : A.Bounds F.orbit)
    (hafj : AFJ n k) : Converges k φ W := by
  let G := F.toGlobalFlow hw H hafj
  obtain ⟨K, hc, hsk, hku⟩ :=
    exists_compact_between (isCompact_sphere _ _) H.openSet H.contains
  have hb := A.closure_bounds H.openSet hc hku H.smooth H.bound
  have he (y : E) (hy : y ∈ G.K) : (G.B y).s = extend (A.S y) :=
    F.global_values hw H hafj y hy
  have hr (w : Ambient n) (_ : w ∈ interior K) :
      ∃ (a : ℝ) (u : Directions n), ∀ y ∈ G.K, (G.B y).s w = a * (G.B y).s u.val := by
    obtain ⟨a, u, hu⟩ := extend_eval w
    exact ⟨a, u, fun y hy => by rw [he y hy, hu, extend_dir]⟩
  obtain ⟨hi, y, hy, hz, _, hlim, γ, hγ, hq, hp, hn⟩ :=
    G.convergence_of_estimates (M := H.M) hk hkn hd isOpen_interior hsk hr
      (fun z hz => by rw [he z hz]; exact (hb z hz).1)
      (fun m z hz => by rw [he z hz]; exact (hb z hz).2 m)
  refine ⟨fun t => G.B (G.z t), G.B y, fun t ht => ⟨G.strict _ (G.mem ht), ?_⟩,
    G.strict y hy, ?_, hlim, γ, hγ, ?_, ?_, ?_⟩
  · rw [← F.represented t ht]
    exact hi t ht
  · rw [← funext (G.values y hy)]
    exact hz
  · rw [← funext (G.values y hy), ← F.represented 0 le_rfl, ← F.density le_rfl (hw 0 le_rfl)]
    exact hq
  · rw [← funext (G.values y hy)]
    exact hp
  · simp_rw [← G.values y hy]
    exact hn

theorem Converges.solution (hk : 0 < k) (h : Converges k φ W) :
    ∃ B : WeakLimit.Support (Ambient n) n, B.Strict ∧ B.Solves k φ := by
  obtain ⟨_, D, _, hs, _, _, γ, hγ, _, hp, _⟩ := h
  have ha := Real.rpow_pos_of_pos hγ (-(1 : ℝ) / k)
  have he : Prescribed k (fun u : Directions n => D.s u.val)
      (fun u => pk k (D.radii u)) :=
    fun u => ⟨_, ⟨hs u, D.principal u⟩, rfl⟩
  exact ⟨dilate D _ ha, fun u i => mul_pos ha (hs u i),
    fun u => pk_rescale hk hγ (congrFun (he.density_unique hp) u)⟩

end ChristoffelMinkowski.Spherical
