# Christoffel–Minkowski Flows (Lean 4)

A Lean 4 formalization of the paper

> **Paul Bryan, Mohammad N. Ivaki, Julian Scheuer**,
> *Christoffel–Minkowski flows*,
> *Transactions of the American Mathematical Society* **376** (2023), no. 4, 2373–2393,
> DOI [`10.1090/tran/8683`](https://doi.org/10.1090/tran/8683), preprint [`arXiv:2005.14680`](https://arxiv.org/abs/2005.14680).

[Theorem 1.1](ChristoffelMinkowski/PaperResult.lean) treats the constrained curvature flow with the normalization in (6.6). [Corollary 1.2](ChristoffelMinkowski/Statements.lean) solves the prescribed curvature problem under the weak convexity assumption. The [proof guide](PROOFS.md) follows the argument through §§1–7.

---

## Verification Status

| Metric | Value |
| :--- | :--- |
| **Toolchain** | `leanprover/lean4:v4.37.0` |
| **Dependencies** | [PaperLib](https://github.com/google-deepmind/formal-papers), [TauCeti](https://github.com/TauCetiProject/TauCeti) and mathlib `v4.37.0`. See the [pinned revisions](Vendor/README.md) and [Lake manifest](lake-manifest.json). |
| **Source text** | Published version, *Trans. Amer. Math. Soc.* **376** (2023), 2373–2393 |
| **Lines of Lean 4** | 73,726 across 537 main and 11 supplementary modules, excluding dependencies and audit scripts |
| **Theorem declarations audited** | 6,719 main and 155 supplementary, including auxiliary lemmas, in separate audits |
| **`sorry` / `admit` count** | **0** |
| **Custom `axiom` count** | **0** |
| **Axioms used** | `[propext, Classical.choice, Quot.sound]` only |

> **AI-Assisted Formalization Notice**
> Lean checks the proofs of the formal statements. Readers should compare the definitions and hypotheses with the published paper, especially the normalization of the limit in Theorem 1.1.

---

## Theorem & Lemma Index (Paper → Lean 4)

The declarations below belong to the namespace `ChristoffelMinkowski`. Equation and page numbers refer to the published version.

### 1. Main Results

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** | Global existence and uniqueness for (1.4), preservation of $W_{n-k}$ and smooth convergence with (6.6), $1\le k\le n$. | `Paper.theorem_1_1_normalized`, `Paper.existsUnique_equation` | [PaperResult.lean](ChristoffelMinkowski/PaperResult.lean) |
| **Corollary 1.2** | Smooth, strictly convex solution of (1.1) under the weak inequality in (1.3), $1\le k<n$. | `Paper.corollary_1_2` | [Statements.lean](ChristoffelMinkowski/Statements.lean) |
| **Corollary 1.2, area measures** | Uniqueness after centering and regularity of every convex body with the prescribed area measure. | `Paper.corollary_1_2_centered`, `Paper.corollary_1_2_measure` | [PaperCorollary.lean](ChristoffelMinkowski/PaperCorollary.lean) |

### 2. Geometry and Estimates in §§1–5

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| **§1, quermassintegrals** | First variation and the representation by area measures. | `Introduction.parallel_volume_derivative`, `Introduction.quermass_measure` | [Quermass.lean](ChristoffelMinkowski/Quermass.lean) |
| **Eq. (1.5)** | Mixed-volume inequality and equality up to homothety. Prescribed area measures determine a body up to translation. | `Introduction.minimum_1_5`, `Introduction.solution_translate` | [MixedMinimum.lean](ChristoffelMinkowski/MixedMinimum.lean) |
| **Eqs. (1.6)–(1.7)** | Necessary and sufficient conditions for the classical Minkowski problem. | `Introduction.minkowski_iff` | [SurfaceMeasure.lean](ChristoffelMinkowski/SurfaceMeasure.lean) |
| **§1, Zhang’s theorem** | Openness of the set of realizable even data in the Hölder topology. | `Zhang.zhang_6_8` | [Zhang.lean](ChristoffelMinkowski/Zhang.lean) |
| **§1, condition (2)** | An example showing that the weak convexity assumption is not necessary. | `Paper.guan_ma_not_necessary` | [Nonnecessity.lean](ChristoffelMinkowski/Nonnecessity.lean) |
| **§2, Gauss equation** | The induced connection and curvature commutator in local coordinates. | `Spherical.gauss_equation` | [GaussEquation.lean](ChristoffelMinkowski/GaussEquation.lean) |
| **Lemma 2.1** | Evolution equations in a principal frame, including the initial time. | `Spherical.lemma_2_1`, `Spherical.lemma_2_1_initial` | [EndpointEvolution.lean](ChristoffelMinkowski/EndpointEvolution.lean) |
| **Proposition 3.1** | Pinching with a constant independent of the existence interval. | `Spherical.finite_pinching` | [FinitePinching.lean](ChristoffelMinkowski/FinitePinching.lean) |
| **Remark 3.2** | Tensor estimate for a nonnegative multiplier under the gradient and reaction inequalities. | `Spherical.remark_3_2` | [GeneralPinching.lean](ChristoffelMinkowski/GeneralPinching.lean) |
| **Remark 3.3** | Persistence of strict convexity at a smooth endpoint. | `Spherical.remark_3_3` | [EndpointConvex.lean](ChristoffelMinkowski/EndpointConvex.lean) |
| **Lemma 4.1** | Conservation of $\int s p_k\thinspace d\omega$, monotonicity of $\int s\varphi\thinspace d\omega$ and the equality case. | `Spherical.lemma_4_1`, `Spherical.stationary_motion` | [PaperMonotonicity.lean](ChristoffelMinkowski/PaperMonotonicity.lean) |
| **Lemmas 4.2–4.3** | Bounds for the centered support, inradius and global term $\mu$. | `Spherical.finite_size` | [FiniteSize.lean](ChristoffelMinkowski/FiniteSize.lean) |
| **Lemmas 5.1–5.3** | Persistence of interior balls, upper curvature bounds and a positive lower bound for $F$ on finite intervals. | `Spherical.finite_estimates` | [PaperFinite.lean](ChristoffelMinkowski/PaperFinite.lean) |

### 3. Long-Time Existence and Convergence in §6

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| **Short-time existence** | Construction of the smooth motion for the prescribed initial embedding. | `Short.short_time` | [ShortExistence.lean](ChristoffelMinkowski/ShortExistence.lean) |
| **Lemmas 6.1–6.2** | Hölder estimates for the speed and the spatial derivatives of the radial function. | `Spherical.lemma_6_1`, `Spherical.lemma_6_2` | [FullInterval.lean](ChristoffelMinkowski/FullInterval.lean) |
| **Proposition 6.3** | Continuation past any proposed finite maximal time. | `Continuation.proposition_6_3` | [Continuation.lean](ChristoffelMinkowski/Continuation.lean) |
| **Eq. (6.5)** | Local maximum estimate for every positive exponent. | `Spherical.equation_6_5` | [LocalMaximum.lean](ChristoffelMinkowski/LocalMaximum.lean) |
| **Lemmas 6.4–6.5** | A uniform positive lower bound for $F$ and uniform smooth estimates after centering. | `Spherical.lemma_6_4`, `Spherical.lemma_6_5` | [PaperGlobal.lean](ChristoffelMinkowski/PaperGlobal.lean) |
| **End of §6** | Smooth convergence of the centered hypersurfaces in the inverse Gauss parametrization. | `Spherical.theorem_1_1` | [StrictTheorem.lean](ChristoffelMinkowski/StrictTheorem.lean) |
| **Eq. (6.6)** | Uniqueness of the centered body and $\gamma$ at fixed $W_{n-k}$. | `Paper.unique_limit_6_6` | [PaperLimit.lean](ChristoffelMinkowski/PaperLimit.lean) |
| **Eqs. (6.6) and (1.1)** | Dilation by $\gamma^{-1/k}$ and the criterion $\gamma=1$ for the unscaled limit. | `Paper.scale_limit`, `Paper.original_density_iff` | [PaperDilation.lean](ChristoffelMinkowski/PaperDilation.lean) |
| **Original parametrization** | Smooth convergence with the initial labels fixed, using additional decay estimates. | `Spherical.theorem_1_1_fixed_labels` | [FixedLabels.lean](ChristoffelMinkowski/FixedLabels.lean) |

### 4. The Weakly Convex Case in §7

| Paper Result | Description | Lean 4 Declaration(s) | File |
| :--- | :--- | :--- | :--- |
| **Lemma 7.1** | Approximation by strictly convex data with vanishing first moment. | `Spherical.lemma_7_1` | [LemmaSeven.lean](ChristoffelMinkowski/LemmaSeven.lean) |
| **Lemma 7.1, minimization** | Existence and uniqueness of the interior minimizer on the closed body. | `Paper.lemma_7_1_closed` | [ClosedEntropy.lean](ChristoffelMinkowski/ClosedEntropy.lean) |
| **§1, condition (3)** | Continuity of the homotopy in the $C^\infty$ topology, including both endpoints. | `Spherical.continuous_homotopy` | [FullHomotopy.lean](ChristoffelMinkowski/FullHomotopy.lean) |
| **§7, uniform estimates** | Bounds of every order along the family after translation to Steiner point zero. | `Paper.section_7_estimates` | [UniformHomotopy.lean](ChristoffelMinkowski/UniformHomotopy.lean) |
| **§7, Guan–Ma** | Positive definiteness of the limiting support Hessian. | `GuanMa.constant_rank` | [GuanMaFullRank.lean](ChristoffelMinkowski/GuanMaFullRank.lean) |
| **Proof of Corollary 1.2** | Passage from strict solvability to a smooth solution for weakly convex data. | `Spherical.weak_case_from_strict` | [GuanMaFamily.lean](ChristoffelMinkowski/GuanMaFamily.lean) |

---

## Formalization & Translation Notes

### 1. Theorem 1.1 and the normalization in (6.6)

Let $s_0$ denote the initial support function and $\tilde s_\infty$ the support function of the centered limit. With $p_k[s]=p_k(\bar\nabla^2s+s\bar g)$, Lemma 4.1 and (6.6) yield

$$
p_k[\tilde s_\infty]=\gamma\varphi,
$$

$$
\gamma=\frac{\displaystyle\int_{\mathbb{S}^n}s_0\thinspace p_k[s_0]\thinspace d\omega}
{\displaystyle\int_{\mathbb{S}^n}\tilde s_\infty\thinspace \varphi\thinspace d\omega}.
$$

The flow preserves $W_{n-k}$. Dilation of the centered limit by $\gamma^{-1/k}$ yields a solution of (1.1). For example, when $n=2$, $k=1$ and $\varphi=1$, the [unit sphere](ChristoffelMinkowski/Supplement/StationaryEmbedding.lean) is stationary with $p_1=2$. In this case the solution of (1.1) has radius $1/2$.

### 2. Smooth convergence and the choice of parameters

The proof at the end of §6 identifies all subsequential limits up to translation. The centroid fixes the translation. [StrictTheorem.lean](ChristoffelMinkowski/StrictTheorem.lean) proves smooth convergence in the inverse Gauss parametrization. The additional argument in [FixedLabels.lean](ChristoffelMinkowski/FixedLabels.lean) uses decay of the normal speed to prove smooth convergence with the original labels in (1.4).

### 3. The comparisons in §4 and the difference quotient in §6

Page 2376 defines $p_j$ as the elementary symmetric sum of degree $j$ in the principal radii. Lean uses this definition in [`pk`](ChristoffelMinkowski/Radii.lean).

Let $\tilde s$ be the support function with the centroid as origin. Write $a=\min\tilde s$, $b=\max\tilde s$ and $p_j=p_j[\tilde s]$. With this convention the comparison in Lemma 4.2 reads

$$
\frac{1}{|\mathbb{S}^n|}\int_{\mathbb{S}^n}\tilde s p_k\thinspace d\omega
\le \binom{n}{k}b^{k+1}.
$$

The bounds in Lemma 4.3 follow by taking $j=k-1$ and $j=k$ in the inequalities

$$
\binom{n}{j}a^j
\le \frac{1}{|\mathbb{S}^n|}\int_{\mathbb{S}^n}p_j\thinspace d\omega
\le \binom{n}{j}b^j.
$$

See [MixedComparison.lean](ChristoffelMinkowski/MixedComparison.lean) and the [area-measure formula](PROOFS.md#the-two-normalizations-of-area-measure).

In Lemma 6.2, let $\xi$ denote the local coordinates and $\delta_\tau$ the difference quotient in the direction $e_\ell$. Equation (6.1) reads $\partial_t\rho=v(\mu(t)f(\nu)-F(A))$. The multiplier $\mu(t)$ is independent of $\xi$, whereas $v$ depends on $\xi$. Thus the last display on p. 2387 should read

$$
\partial_t\delta_\tau\rho
=\mu(t)\delta_\tau(vf)-\delta_\tau(vF).
$$

The factor $v$ is evaluated at each of the two points. This accounts for the term containing $\partial_{\xi_\ell}v$ in the first calculation on p. 2388. See [the calculation in Lean](PROOFS.md#the-difference-quotient-in-lemma-62).

### 4. The strict and weak cases

[VerifyStrict.lean](VerifyStrict.lean) checks that Theorem 1.1 is independent of the constant rank theorem and the approximation argument in §7. For Corollary 1.2, [GuanMaFullRank.lean](ChristoffelMinkowski/GuanMaFullRank.lean) proves the required full-rank conclusion by a minimum principle for the least principal radius. A related proof on the round sphere appears in [crt-viscosity](https://github.com/mohammadivaki/crt-viscosity/blob/dfad9419f3cc04437d1ce74f7dae66f433162b10/CrtViscosity/Applications/SpaceformApps.lean#L289).

---

## Repository Structure

```
.
├── ChristoffelMinkowski.lean      Main import
├── ChristoffelMinkowski/
│   ├── PaperResult.lean           Theorem 1.1 with (6.6)
│   ├── Statements.lean            Corollary 1.2
│   ├── Supplement.lean            Separate import for the supplementary proofs
│   └── Supplement/                Examples and alternative arguments
├── PROOFS.md                      Detailed guide to the proofs
├── formalization.yaml             Paper, toolchain and theorem metadata
├── Verify.lean                    Main axiom and proof dependency checks
├── VerifyStrict.lean              Import check for Theorem 1.1
├── VerifySupplement.lean          Supplementary axiom checks
├── VerifyExport.py                Optional replay of exported proofs
├── Vendor/                        PaperLib and TauCeti sources and licenses
├── lakefile.toml                  Lake configuration
├── lake-manifest.json             Pinned package revisions
└── lean-toolchain                 Lean version
```

---

## Building & Auditing Locally

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```bash
lake exe cache get
lake build ChristoffelMinkowski ChristoffelMinkowski.Supplement
lake env lean Verify.lean
lake env lean VerifyStrict.lean
lake env lean VerifySupplement.lean
```

The three audit scripts reject any axiom outside `[propext, Classical.choice, Quot.sound]`. For an additional check, run `python3 VerifyExport.py` after building. The script exports selected theorems with their dependencies and replays them using six checkers in the pinned toolchain.

The bundled PaperLib and TauCeti modules retain their upstream licenses. See [Vendor/README.md](Vendor/README.md) for attribution and exact revisions.
