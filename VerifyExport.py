"""Replay selected results and their dependencies with the Lean 4.37 toolchain.

Run python3 VerifyExport.py after building the library. Only the Python
standard library is needed. Temporary files include a large theorem export.
"""

from pathlib import Path
import json
import os
import subprocess
import tempfile


RESULTS = (
    "Paper.theorem_1_1_normalized",
    "Paper.corollary_1_2",
    "Paper.normalized_homotopy",
    "Paper.lemma_7_1_closed",
    "Paper.Flow.volume_constant",
    "Spherical.lemma_2_1_initial",
    "Spherical.remark_3_2",
    "Spherical.remark_3_3",
    "Spherical.stationary_motion",
    "Spherical.finite_estimates",
    "Spherical.lemma_6_1",
    "Spherical.lemma_6_1_fixed_labels",
    "Spherical.lemma_6_2",
    "Spherical.equation_6_5",
    "Spherical.lemma_6_4",
    "Spherical.lemma_6_5",
    "Introduction.minkowski_iff",
    "Introduction.necessary_all",
    "Introduction.quermass_measure",
    "Introduction.parallel_volume_derivative",
    "Introduction.prescribed_iff_areaMeasure",
    "Spherical.continuous_homotopy",
    "Spherical.measure_conditions",
    "Zhang.zhang_6_8",
    "Zhang.boundary_neighborhood",
    "Zhang.range_radial_eq_frontier",
    "Introduction.quermass_surface_area",
    "Introduction.minimum_1_5",
    "Introduction.minimum_normalized_iff",
    "Spherical.lemma_2_1",
    "Spherical.lemma_4_1_of_positive",
    "Spherical.full_intervals",
    "Paper.section_7_estimates",
    "Spherical.theorem_1_1_fixed_labels_rescaled",
    "Paper.flow_iff",
    "Paper.existsUnique_flow",
    "Spherical.strictInitial_iff_initialHypersurface",
    "Spherical.gauss_equation",
    "Spherical.UnitGradient.CoordinateFrame.gauss_inner",
    "Paper.principal_radii_curvatures",
    "Paper.principal_radii_of_curvatures",
    "Paper.isC2Plus_iff_radius_pos",
    "Paper.support_radius_criterion",
    "Paper.guan_ma_not_necessary",
    "Paper.corollary_1_2_measure",
    "Paper.corollary_1_2_centered",
    "Paper.unique_6_6",
    "Paper.dilation_ratio",
    "Paper.unique_limit_6_6",
    "Paper.existsUnique_equation",
    "Paper.Flow.unique_on",
    "Paper.bodyOf_dilate",
)


def main():
    project = Path(__file__).resolve().parent
    environment = dict(os.environ, LEAN_ABORT_ON_PANIC="1")
    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=project, text=True, env=environment
    ).strip()
    binaries = Path(prefix) / "bin"

    def run(*cmd, **kwargs):
        print("+", *cmd, flush=True)
        subprocess.run(cmd, check=True, cwd=project, env=environment, **kwargs)

    with tempfile.TemporaryDirectory(prefix="cmflow-") as directory:
        export = Path(directory) / "results.ndjson"
        names = ["ChristoffelMinkowski." + name for name in RESULTS]
        with export.open("wb") as stream:
            run("lake", "env", "leanexport", "ChristoffelMinkowski", "--", *names, stdout=stream)
        if export.stat().st_size == 0:
            raise RuntimeError("The export is empty")
        print("Exported", len(names), "results and their dependencies", flush=True)
        run(binaries / "leanchecker", "--silent", "--from-export", export)
        run(binaries / "leanchecker-paranoid", "--silent", "--from-export", export)
        run(binaries / "lean4lean", "--import", export)
        config = Path(directory) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "num_threads": 4,
            "stack_size_bytes": 268435456,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "pp_declars": [],
            "print_success_message": True,
        }), encoding="utf-8")
        run(binaries / "nanoda_bin", config)
        run(binaries / "con-leche", "--verified", "--jobs=3", export)
        run(binaries / "con-ron", "--verified", "--jobs=3", export)
    print("All six checks passed.")


if __name__ == "__main__":
    main()
