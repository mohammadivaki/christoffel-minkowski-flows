# Imported Lean libraries

The two subdirectories contain unmodified Lean source files for the modules used in this project and their dependencies.

* [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/tree/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib), commit `a83cc06f548cf3e81555fba2de928e8d66fbe8e5`. See [PaperLib/LICENSE](PaperLib/LICENSE).
* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti), commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`. See [TauCeti/LICENSE](TauCeti/LICENSE).

The libraries use Lean 4.37.0. Their source is included to avoid requiring the complete collections of formalizations. The two license files apply to the respective subdirectories. Changes to the statements or proofs of the paper being formalized belong in the top-level `ChristoffelMinkowski` directory.

The convex geometry proofs use PaperLib's mixed volumes, area measures, Wulff variations, Blaschke selection and Steiner point. The proof of convergence in the original parametrization also uses the spherical Poincaré inequality. The proof of the neighborhood theorem quoted in §1 uses the interior Schauder estimate for elliptic equations from TauCeti.

The parabolic arguments use the Cauchy problem, weak Harnack, Evans–Krylov and interior Schauder estimates. The elliptic arguments use the Gårding cone, concavity and ellipticity of the elementary symmetric function. The local files [LinearCylinder](../ChristoffelMinkowski/LinearCylinder.lean), [FrozenExpr](../ChristoffelMinkowski/FrozenExpr.lean), [FrozenEquation](../ChristoffelMinkowski/FrozenEquation.lean) and [SchauderNorm](../ChristoffelMinkowski/SchauderNorm.lean) adapt parts of [SchauderStep](PaperLib/Analysis/PDE/EvansKrylov/SchauderStep.lean). The file headers identify the changes and the license.
