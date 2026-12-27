module

public import ChristoffelMinkowski.LinearCylinder
import all PaperLib.Analysis.PDE.EvansKrylov.SchauderStep
import Mathlib.Analysis.Matrix.Normed

/-!
# Freezing the multiplier in the spatial derivatives

At a fixed time the multiplier is a real parameter. We put
this parameter in the time slot of the jet map. Only its Hölder
estimate is used when we compare the jets at two different times.
-/

@[expose] public section
noncomputable section

open Filter Function Matrix Metric Set Topology TauCeti TauCeti.PDE
open scoped ContDiff Matrix.Norms.Elementwise NNReal BoundedContinuousFunction
open PaperLib.Analysis.PDE.EvansKrylov

namespace ChristoffelMinkowski.SpatialSchauder

variable {n : ℕ}

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev MatField (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Jets (n : ℕ) := Space n × ℝ × ℝ × Space n × MatField n
abbrev Scalar (n : ℕ) := Space n → ℝ → ℝ
abbrev Region (n : ℕ) := Set (Space n × ℝ)

def spatial (l : List (Fin n)) : List (ParDir n) := l.map Sum.inl

def partials (l : List (Fin n)) (u : Scalar n) := parDeriv (spatial l) (uncurry u)

def shifts (c : ℝ) (q : Jets n) : Jets n := (q.1,c,q.2.2)

def jet (c : ℝ) (u : Scalar n) (z : Space n × ℝ) : Jets n := shifts c (jetMap u z)

def variableJet (μ : ℝ → ℝ) (u : Scalar n) (z : Space n × ℝ) := jet (μ z.2) u z

def lin (G : Jets n → ℝ) (q : Jets n) : MatField n :=
  fun i j => fderiv ℝ G q (0,0,0,0,Matrix.single i j 1)

variable {u : Scalar n} {z : Space n × ℝ} {c : ℝ} {G : Jets n → ℝ}

theorem shifts_smooth (c : ℝ) : ContDiff ℝ ∞ (shifts (n := n) c) := by
  unfold shifts; fun_prop

theorem jet_smooth (hu : ContDiffAt ℝ ∞ (uncurry u) z) (c : ℝ) : ContDiffAt ℝ ∞ (jet c u) z :=
  (shifts_smooth c).contDiffAt.comp z (jetMap_contDiffAt hu)

theorem shifts_deriv {q : Jets n} (hG : ContDiffAt ℝ ∞ G (shifts c q))
    (v : Jets n) (hv : v.2.1 = 0) :
    fderiv ℝ (G ∘ shifts c) q v = fderiv ℝ G (shifts c q) v := by
  have hh : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
  have he (t : ℝ) : shifts c (q+t • v) = shifts c q + t • v := by
    exact Prod.ext rfl (Prod.ext (by simp [shifts,hv]) rfl)
  have h₀ : (fun t : ℝ => q+t • v) 0 = q := by simp
  have hg := (hG.comp q (shifts_smooth c).contDiffAt).differentiableAt (by simp)
  have h₁ := (hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh h₀.symm)
  have h₂ : HasDerivAt (fun t : ℝ => shifts c q + t • v) v 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (shifts c q))
  exact h₁.unique (((hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 h₂ (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => congrArg G (he t)))

theorem partial_comp (hu : ContDiffAt ℝ ∞ (uncurry u) z)
    (hG : ContDiffAt ℝ ∞ G (jet c u z)) (d : Fin n) :
    parDeriv [Sum.inl d] (fun w => G (jet c u w)) z =
      fderiv ℝ G (jet c u z) (EuclideanSpace.single d 1,0,0,0,0) +
      fderiv ℝ G (jet c u z) (0,0,1,0,0) * partials [d] u z +
      (∑ i : Fin n, fderiv ℝ G (jet c u z) (0,0,0,EuclideanSpace.single i 1,0) *
        partials [d,i] u z) +
      ∑ i : Fin n, ∑ j : Fin n, lin G (jet c u z) i j * partials [d,i,j] u z := by
  have hc : ContDiffAt ℝ ∞ (G ∘ shifts c) (jetMap u z) :=
    hG.comp (jetMap u z) (f := shifts c) (shifts_smooth c).contDiffAt
  have he := parDeriv_comp_jetMap hu hc (.inl d)
  have he' := shifts_deriv (q := jetMap u z) (c := c) hG
  simp only [dirVec,eVec,EuclideanSpace.single,PiLp.single_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,add_zero] at he
  simp_rw [he' (jetEmbX d) rfl,he' jetEmbZ rfl,fun i => he' (jetEmbP i) rfl,
    fun i j => he' (jetEmbR i j) rfl] at he
  exact he

theorem agree_on_slice {U : Set (Space n)} (hU : IsOpen U) (hz : z.1 ∈ U)
    {f g : Space n × ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (he : ∀ x ∈ U, f (x,z.2) = g (x,z.2)) (i : Fin n) :
    parDeriv [Sum.inl i] f z = parDeriv [Sum.inl i] g z := by
  have h : (fun x => f (x,z.2)) =ᶠ[𝓝 z.1] (fun x => g (x,z.2)) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) he
  have hf' := hasFDerivAt_slice_fst (hf.differentiableAt (by simp))
  have hg' := hasFDerivAt_slice_fst (hg.differentiableAt (by simp))
  exact DFunLike.congr_fun (hf'.unique (hg'.congr_of_eventuallyEq h)) (EuclideanSpace.single i 1)

end ChristoffelMinkowski.SpatialSchauder
