# The Borsuk Number of the Complex Projective Plane Projector Set

Lean 4 formalization and kernel-checked verification package for the paper determining the exact Borsuk number of the rank-1 orthogonal projector manifold $\mathcal{P}_1(\mathbb{C}^3) \cong \mathbb{C}P^2$:

$$
a\!\left(\mathcal{P}_1(\mathbb{C}^3)\right) = 9,
$$

under the Frobenius (Hilbert–Schmidt) metric $d_F(P, Q) = \|P - Q\|_F$, together with the Euclidean $\mathbb{R}^8$ model $\mathcal{P}_1^{\mathbb{R}^8}$, exact unitary-orbit extensions for Hermitian spectra $\operatorname{diag}(\lambda_1, \lambda_2, \lambda_3)$, and the verification that the 9-point ACPRK Voronoi cell has diameter $\sqrt{2}$.

## Formalized Results

1. **Compactness and diameter ([BorsukCP2Model.lean](BorsukCP2Model.lean)):**
   `projectorSet` is compact and satisfies $\operatorname{diam}(\mathcal{P}_1(\mathbb{C}^3)) = \sqrt{2}$ (both in Hermitian matrix coordinates and via the isometric embedding into $\mathbb{R}^8$).
2. **Explicit 9-piece upper bound ([BorsukCP2UpperBound.lean](BorsukCP2UpperBound.lean)):**
   Nine explicit perturbed closed Frobenius caps centered at `capCenter epsParam j r` ($j, r \in \operatorname{Fin} 3$, $\varepsilon = 1/5000$, threshold $\tau = 1/2 + \varepsilon/8$) cover $\mathcal{P}_1(\mathbb{C}^3)$, each with diameter $\le \sqrt{2 - 2/20000^2} < \sqrt{2}$.
3. **Unitary-orbit extensions ([BorsukCP2UnitaryOrbit.lean](BorsukCP2UnitaryOrbit.lean)):**
   Every Hermitian unitary orbit $\mathcal{O}_\lambda$ admits a 9-piece small-diameter cover, and for two-eigenvalue orbits ($\lambda_1, \lambda_2, \lambda_3$ taking exactly two distinct values) its Borsuk number is strictly $9$.
4. **ACPRK Voronoi cell counterexample ([BorsukCP2VoronoiCounterexample.lean](BorsukCP2VoronoiCounterexample.lean)):**
   Both the strict and closed Voronoi cells centered at `acprkCenter 0 0` (among the 9 Hesse SIC centers generated from $(0, 1, -1)/\sqrt{2}$) have Frobenius diameter equal to $\sqrt{2}$, explaining why metric Voronoi cells alone cannot yield an upper bound strictly below $\sqrt{2}$.
5. **Spectral lower bound ([BorsukCP2HermitianLowerBound.lean](BorsukCP2HermitianLowerBound.lean)):**
   Via a metric partition of unity, homogeneous lift $\Phi_\varphi$, uniform $S^5$ quadratic expectation $G(B) = 3\,\mathbb{E}_{z \in S^5}[\Phi_\varphi(B^{1/2}z)]$, and continuous functional calculus splitting $H(A) = G(A^+) - G(A^-)$ on $3 \times 3$ Hermitian matrices $\cong \mathbb{R}^9$, any cover of size $\le 8$ contradicts the classical $S^8 \to \mathbb{R}^8$ Borsuk–Ulam theorem (`BorsukUlamNineEightStatement`).
6. **Unconditional end-to-end assembly ([BorsukCP2Main.lean](BorsukCP2Main.lean)):**
   Imports the vendored Apache-2.0 Borsuk–Ulam theorem `OAI.BorsukNine.SimplicialChains.odd_sphere_dimension_bound` (`OAI.Geometry.Borsuk.Simplicial.UnitRadial`) to discharge `BorsukUlamNineEightStatement` unconditionally with standard axioms only (`[propext, Classical.choice, Quot.sound]`, zero custom axioms, zero `sorry`).

## Architecture & Module Inventory

| Layer | Modules | Imports `OAI`? | Axioms |
| --- | --- | --- | --- |
| **Local pure-Mathlib core** | [BorsukCP2Model.lean](BorsukCP2Model.lean)<br>[BorsukCP2UpperBound.lean](BorsukCP2UpperBound.lean)<br>[BorsukCP2UnitaryOrbit.lean](BorsukCP2UnitaryOrbit.lean)<br>[BorsukCP2VoronoiCounterexample.lean](BorsukCP2VoronoiCounterexample.lean)<br>[BorsukCP2HermitianLowerBound.lean](BorsukCP2HermitianLowerBound.lean) | No (`0` imports) | `[propext, Classical.choice, Quot.sound]` |
| **Vendored Borsuk–Ulam library** | `OAI/Geometry/Borsuk/**/*.lean` (`31` files, recorded in [oai-borsuk-upstream-manifest.json](oai-borsuk-upstream-manifest.json)) | Upstream `openai/math` (`3344da59991ed94f9ba711217b29c1d760badfa6`, Apache-2.0) | `[propext, Classical.choice, Quot.sound]` |
| **Unconditional endpoint bundle** | [BorsukCP2Main.lean](BorsukCP2Main.lean) (`9` `#print axioms` theorems) | Yes (`OAI.Geometry.Borsuk.Simplicial.UnitRadial`) | `[propext, Classical.choice, Quot.sound]` |

See [FORMALIZATION_BOUNDARY_REPORT.md](FORMALIZATION_BOUNDARY_REPORT.md) for the complete trust-boundary audit, SHA-256 toolchain pins, and axiom-free scope inventory.

## Building & Verifying

Pinned toolchain: **Lean `leanprover/lean4:v4.34.1`** and **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`** ([lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json)). All Lake targets enable `weakLeanArgs = ["--trust=0"]`.

```powershell
# Download Mathlib cache if needed, then compile every target with --trust=0
lake exe cache get
lake build

# Independently replay BorsukCP2Main with Lean's fresh kernel checker
lake env leanchecker --fresh BorsukCP2Main
```

Signed host verification receipts follow the Paper Infrastructure receipt protocol (SSRN Scholarly Paper 7237460, DOI [`10.2139/ssrn.7237460`](https://doi.org/10.2139/ssrn.7237460)) via [borsuk-cp2-local-kernel-policy.json](borsuk-cp2-local-kernel-policy.json), [borsuk-cp2-full-kernel-policy.json](borsuk-cp2-full-kernel-policy.json), and [borsuk-cp2-kernel-check.py](borsuk-cp2-kernel-check.py).

## License & Citation

- **Local formalization & verification scripts:** [MIT License](LICENSE).
- **Vendored `OAI/Geometry/Borsuk/**` modules:** Apache License 2.0 (see [NOTICE](NOTICE) and [oai-borsuk-upstream-manifest.json](oai-borsuk-upstream-manifest.json)).
- **Citation:** See [CITATION.cff](CITATION.cff).
