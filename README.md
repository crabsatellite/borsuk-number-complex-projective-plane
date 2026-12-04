<!-- AUTOGEN:research-state START -->
## Current research status / 当前研究状态

Generated from the strategy registry. This block is authoritative for current
state; dated project notes and receipts below retain their historical scope.

- `borsuk-number-complex-projective-plane`: current research stage **kernel-only**; public edition **kernel-only**; SSRN **not-recorded** (—).

See `RESEARCH_STATUS.json` for identifiers and next actions. Do not edit this block.
<!-- AUTOGEN:research-state END -->

# The Borsuk Number of the Complex Projective Plane Projector Set

Alex Chengyu Li's paper and Kernel-Only Lean 4 formalization determine the exact Borsuk number of the rank-one orthogonal projector set $\mathcal{P}_1(\mathbb{C}^3) \cong \mathbb{C}P^2$ under the Frobenius metric $d_F(P,Q)=\|P-Q\|_F$.

$$
b\!\left(\mathcal{P}_1(\mathbb{C}^3)\right) = 9.
$$

The projector set embeds isometrically in $\mathbb{R}^8$. The universal covering assertion for arbitrary bounded sets in $\mathbb{R}^8$ remains open.

[Paper (PDF)](Borsuk-Number-Complex-Projective-Plane.pdf) · [LaTeX source](paper.tex) · [Bibliography](references.bib) · [Verified Lean source at `df10a69`](https://github.com/crabsatellite/borsuk-number-complex-projective-plane/tree/df10a69de73d6096cea0226d450c7e512f9bdcf4)

## Formalized Results

1. **Compactness and diameter ([BorsukCP2Model.lean](BorsukCP2Model.lean)):**
   `projectorSet` is compact and satisfies $\operatorname{diam}(\mathcal{P}_1(\mathbb{C}^3)) = \sqrt{2}$ (both in Hermitian matrix coordinates and via the isometric embedding into $\mathbb{R}^8$).
2. **Explicit 9-piece upper bound ([BorsukCP2UpperBound.lean](BorsukCP2UpperBound.lean)):**
   Nine explicit perturbed closed Frobenius caps centered at `capCenter epsParam j r` ($j, r \in \operatorname{Fin} 3$, $\varepsilon = 1/5000$, threshold $\tau = 1/2 + \varepsilon/8$) cover $\mathcal{P}_1(\mathbb{C}^3)$, each with diameter $\le \sqrt{2 - 2/20000^2} < \sqrt{2}$.
3. **Unitary-orbit extensions ([BorsukCP2UnitaryOrbit.lean](BorsukCP2UnitaryOrbit.lean)):**
   Every complete nonscalar fixed-spectrum unitary orbit of Hermitian $3\times 3$ matrices admits a nine-piece cover of strictly smaller diameter. Orbits with exactly two distinct eigenvalues have Borsuk number nine.
4. **Hesse Voronoi diameter ([BorsukCP2VoronoiCounterexample.lean](BorsukCP2VoronoiCounterexample.lean)):**
   The strict and closed Voronoi cells at the representative Hesse center `acprkCenter 0 0` both have Frobenius diameter $\sqrt{2}$. These cells belong to the nine-center configuration used in the numerical experiments of `acprk`.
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

The trust-boundary audit lists the exact checked declarations, allowed standard axioms, and SHA-256 toolchain pins. [Formalization report](FORMALIZATION_BOUNDARY_REPORT.md)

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

- The manuscript PDF, LaTeX source, and bibliography are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- The original formalization and verification scripts are licensed under [MIT](LICENSE).
- The vendored `OAI/Geometry/Borsuk/**` modules are licensed under the [Apache License 2.0](LICENSE-APACHE-2.0). [NOTICE](NOTICE) · [Upstream manifest](oai-borsuk-upstream-manifest.json)
- [Citation metadata](CITATION.cff)
