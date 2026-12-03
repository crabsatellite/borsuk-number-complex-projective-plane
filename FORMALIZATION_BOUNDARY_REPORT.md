# Formalization Trust-Boundary & Kernel Verification Report

**Project:** *The Borsuk Number of the Complex Projective Plane Projector Set* (`crabsatellite/borsuk-number-complex-projective-plane`)
**Trust Architecture:** 100% kernel-only (`--trust=0`, `leanchecker --fresh`, zero `axiom` declarations, zero reference gates, zero `sorry`)

## 1. Two-Tier Kernel-Only Isolation

1. **`local-pure` policy ([borsuk-cp2-local-kernel-policy.json](borsuk-cp2-local-kernel-policy.json)):**
   - Scope: [BorsukCP2Model.lean](BorsukCP2Model.lean), [BorsukCP2UpperBound.lean](BorsukCP2UpperBound.lean), [BorsukCP2UnitaryOrbit.lean](BorsukCP2UnitaryOrbit.lean), [BorsukCP2VoronoiCounterexample.lean](BorsukCP2VoronoiCounterexample.lean), [BorsukCP2HermitianLowerBound.lean](BorsukCP2HermitianLowerBound.lean).
   - Isolation guarantee: None of these 5 modules import `OAI`. In `--mode local-pure`, [borsuk-cp2-kernel-check.py](borsuk-cp2-kernel-check.py) compiles all 5 modules into a clean temporary directory without `OAI` present, audits `#print axioms` on 12 theorems, and replays the compiled environment using `leanchecker --fresh`.
   - Audited declarations (allowed axioms `[propext, Classical.choice, Quot.sound]`):
     - `BorsukCP2.isCompact_projectorSet`
     - `BorsukCP2.diam_projectorSet`
     - `BorsukCP2.diam_projectorSetR8`
     - `BorsukCP2.borsukNumber_projectorSetR8_eq`
     - `BorsukCP2.closedCap_diam_le`
     - `BorsukCP2.closedCap_diam_lt_sqrt_two`
     - `BorsukCP2.hasSmallCover_nine`
     - `BorsukCP2.unitaryOrbit_hasSmallCover_nine`
     - `BorsukCP2.two_eigenvalue_unitaryOrbit_hasSmallCover_iff`
     - `BorsukCP2.diam_acprkStrictVoronoiCell0`
     - `BorsukCP2.diam_acprkClosedVoronoiCell0`
     - `BorsukCP2.not_hasSmallCover_le_eight_of_borsukUlam`

2. **`full-kernel` policy ([borsuk-cp2-full-kernel-policy.json](borsuk-cp2-full-kernel-policy.json)):**
   - Scope: All 5 `local-pure` modules, [BorsukCP2Main.lean](BorsukCP2Main.lean), and all `31` vendored Apache-2.0 modules under `OAI/Geometry/Borsuk/**` pinned by [oai-borsuk-upstream-manifest.json](oai-borsuk-upstream-manifest.json) (`openai/math` commit `3344da59991ed94f9ba711217b29c1d760badfa6`, total `149,411` bytes).
   - Unconditional Borsuk–Ulam bridge: [BorsukCP2Main.lean](BorsukCP2Main.lean) imports `OAI.Geometry.Borsuk.Simplicial.UnitRadial` and proves `BorsukCP2.borsuk_ulam_nine_eight : BorsukUlamNineEightStatement` directly from `OAI.BorsukNine.SimplicialChains.odd_sphere_dimension_bound`.
   - Audited declarations (all 9 in [BorsukCP2Main.lean](BorsukCP2Main.lean), allowed axioms `[propext, Classical.choice, Quot.sound]`):
     - `BorsukCP2.borsuk_ulam_nine_eight`
     - `BorsukCP2.projectorSet_compact_and_diam`
     - `BorsukCP2.upper_bound_nine_explicit_caps`
     - `BorsukCP2.lower_bound_no_eight_cover`
     - `BorsukCP2.borsukNumber_projectorSet_eq_nine`
     - `BorsukCP2.euclidean_eight_projectorSet_borsukNumber_eq_nine`
     - `BorsukCP2.fixed_spectrum_unitaryOrbit_hasSmallCover_nine`
     - `BorsukCP2.two_eigenvalue_unitaryOrbit_borsukNumber_eq_nine`
     - `BorsukCP2.acprk_voronoi_cell_diam_eq_sqrt_two`

## 2. Pinned Toolchain & Dependencies

- **Lean toolchain:** `leanprover/lean4:v4.34.1` ([lean-toolchain](lean-toolchain))
- **`lean.exe` SHA-256:** `fcc4a10077d5fdd575592cea5f2981c91cbd77c490c80bc74407908e57e8b87b`
- **`leanchecker.exe` SHA-256:** `1f18d5f13e24519bc7e21217500b45be36bc6bfde70229556c857e6ad066811f`
- **Mathlib revision ([lake-manifest.json](lake-manifest.json)):** `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Paper Infrastructure Verification Receipts:** Executed under exclusive host lease and signed via Proof Engine Infrastructure (SSRN Scholarly Paper 7237460, DOI [`10.2139/ssrn.7237460`](https://doi.org/10.2139/ssrn.7237460)).
