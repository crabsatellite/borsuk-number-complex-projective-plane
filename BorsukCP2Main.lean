import BorsukCP2Model
import BorsukCP2UpperBound
import BorsukCP2UnitaryOrbit
import BorsukCP2VoronoiCounterexample
import BorsukCP2HermitianLowerBound
import OAI.Geometry.Borsuk.Simplicial.UnitRadial

/-!
# Main Assembly: Borsuk Number of the Complex Projective Plane Projector Set

This module discharges `BorsukUlamNineEightStatement` using the vendored
kernel-only Borsuk–Ulam theorem `OAI.BorsukNine.SimplicialChains.odd_sphere_dimension_bound`
(from `openai/math` @ `3344da59991ed94f9ba711217b29c1d760badfa6`, Apache-2.0) and
combines our upper bound, unitary-orbit cover, `acprk` Voronoi failure, and
Hermitian spectral lower bound into the final kernel-only endpoints.
-/

open scoped Matrix Matrix.Norms.Frobenius BorsukCP2

namespace BorsukCP2

/-- Kernel-only proof of `BorsukUlamNineEightStatement` via
`OAI.BorsukNine.SimplicialChains.odd_sphere_dimension_bound`. -/
theorem borsuk_ulam_nine_eight : BorsukUlamNineEightStatement := by
  intro g hg_cont hg_odd
  by_contra hnone
  push Not at hnone
  let f : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 8) :=
    fun x => OAI.BorsukNine.SimplicialChains.unitRadial (g x)
  have hf_cont : ContinuousOn f {x | ‖x‖ = 1} :=
    (OAI.BorsukNine.SimplicialChains.unitRadial_continuousOn (S := {y | y ≠ 0})
      fun _ hy => hy).comp hg_cont fun x hx => hnone x hx
  have hf_norm : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1 := fun x hx =>
    OAI.BorsukNine.SimplicialChains.unitRadial_norm (hnone x hx)
  have hf_odd : ∀ x, ‖x‖ = 1 → f (-x) = -f x := fun x hx => by
    dsimp [f]
    rw [hg_odd x hx, OAI.BorsukNine.SimplicialChains.unitRadial_neg]
  have hdim := OAI.BorsukNine.SimplicialChains.odd_sphere_dimension_bound 9 8
    (by norm_num) f hf_cont hf_norm hf_odd
  omega

/-- Compactness, affine trace-one Hermitian containment, and diameter `√2` of `projectorSet`. -/
theorem projectorSet_compact_and_diam :
    IsCompact projectorSet ∧
    projectorSet ⊆ traceOneHermitian ∧
    Metric.diam projectorSet = Real.sqrt 2 :=
  ⟨isCompact_projectorSet, projectorSet_subset_traceOneHermitian, diam_projectorSet⟩

/-- Explicit nine closed caps cover `projectorSet` with diameter `≤ √(2 - 2 / 20000²) < √2`. -/
theorem upper_bound_nine_explicit_caps :
    HasSmallCover projectorSet 9 ∧
    (∀ j r : Fin 3, IsClosed (closedCap j r) ∧
      Metric.diam (closedCap j r) ≤ Real.sqrt (2 - 2 / 20000 ^ 2) ∧
      Metric.diam (closedCap j r) < Real.sqrt 2) :=
  ⟨hasSmallCover_nine, fun j r =>
    ⟨isClosed_closedCap j r, closedCap_diam_le j r, closedCap_diam_lt_sqrt_two j r⟩⟩

/-- Eight (or fewer) arbitrary smaller-diameter sets cannot cover `projectorSet`. -/
theorem lower_bound_no_eight_cover :
    ∀ m ≤ 8, ¬ HasSmallCover projectorSet m :=
  fun _ hm => not_hasSmallCover_le_eight_of_borsukUlam borsuk_ulam_nine_eight hm

/-- Exact Borsuk number `b(X) = 9` for `X = {P_x : x ∈ ℂ³, ‖x‖ = 1}` in trace-one Hermitian space. -/
theorem borsukNumber_projectorSet_eq_nine : borsukNumber projectorSet = 9 :=
  borsukNumber_eq_of_cover_and_obstruction hasSmallCover_nine
    fun m hm => lower_bound_no_eight_cover m (Nat.le_of_lt_succ hm)

/-- Exact Borsuk number `b(X) = 9` for the isometric image `projectorSetR8 ⊆ ℝ⁸`. -/
theorem euclidean_eight_projectorSet_borsukNumber_eq_nine :
    IsCompact projectorSetR8 ∧
    Metric.diam projectorSetR8 = Real.sqrt 2 ∧
    borsukNumber projectorSetR8 = 9 :=
  ⟨isCompact_projectorSetR8, diam_projectorSetR8,
    borsukNumber_projectorSetR8_eq.trans borsukNumber_projectorSet_eq_nine⟩

/-- Every nonconstant fixed-spectrum `3 × 3` Hermitian unitary orbit admits a 9-piece smaller-diameter cover. -/
theorem fixed_spectrum_unitaryOrbit_hasSmallCover_nine (lam : Fin 3 → ℝ)
    (hnonconst : ∃ i j : Fin 3, lam i ≠ lam j) :
    HasSmallCover (hermitianUnitaryOrbit lam) 9 :=
  unitaryOrbit_hasSmallCover_nine lam hnonconst

/-- For any two-eigenvalue `3 × 3` Hermitian unitary orbit, `borsukNumber = 9`. -/
theorem two_eigenvalue_unitaryOrbit_borsukNumber_eq_nine (lam : Fin 3 → ℝ)
    (h01 : lam 0 ≥ lam 1) (h12 : lam 1 ≥ lam 2)
    (htwo : lam 0 = lam 1 ∨ lam 1 = lam 2) (hne : lam 0 ≠ lam 2) :
    borsukNumber (hermitianUnitaryOrbit lam) = 9 := by
  have hcov : HasSmallCover (hermitianUnitaryOrbit lam) 9 :=
    (two_eigenvalue_unitaryOrbit_hasSmallCover_iff lam h01 h12 htwo hne 9).mpr hasSmallCover_nine
  apply borsukNumber_eq_of_cover_and_obstruction hcov
  intro m hm
  rw [two_eigenvalue_unitaryOrbit_hasSmallCover_iff lam h01 h12 htwo hne m]
  exact lower_bound_no_eight_cover m (Nat.le_of_lt_succ hm)

/-- Both the strict and closed Voronoi cells of `(0, 1, -1) / √2` in the `acprk` SIC partition
have full diameter `√2`. -/
theorem acprk_voronoi_cell_diam_eq_sqrt_two :
    Metric.diam acprkStrictVoronoiCell0 = Real.sqrt 2 ∧
    Metric.diam acprkClosedVoronoiCell0 = Real.sqrt 2 :=
  ⟨diam_acprkStrictVoronoiCell0, diam_acprkClosedVoronoiCell0⟩

end BorsukCP2

#print axioms BorsukCP2.borsuk_ulam_nine_eight
#print axioms BorsukCP2.projectorSet_compact_and_diam
#print axioms BorsukCP2.upper_bound_nine_explicit_caps
#print axioms BorsukCP2.lower_bound_no_eight_cover
#print axioms BorsukCP2.borsukNumber_projectorSet_eq_nine
#print axioms BorsukCP2.euclidean_eight_projectorSet_borsukNumber_eq_nine
#print axioms BorsukCP2.fixed_spectrum_unitaryOrbit_hasSmallCover_nine
#print axioms BorsukCP2.two_eigenvalue_unitaryOrbit_borsukNumber_eq_nine
#print axioms BorsukCP2.acprk_voronoi_cell_diam_eq_sqrt_two
