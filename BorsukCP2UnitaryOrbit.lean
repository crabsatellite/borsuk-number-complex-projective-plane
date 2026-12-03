import Mathlib.Analysis.Matrix.Spectrum
import BorsukCP2Model
import BorsukCP2UpperBound

/-!
# Nine-Piece Cover of Fixed-Spectrum `3 × 3` Hermitian Unitary Orbits

This module formalizes the corollary from `borsuk-complex-projectors.md`
("同一办法覆盖所有三阶固定谱酉轨道"): for any nonconstant real spectrum
`lam : Fin 3 → ℝ`, the full unitary orbit
`hermitianUnitaryOrbit lam = {U diag(lam) U* : U ∈ U(3)}` equipped with the
Frobenius metric satisfies:
- `diam (hermitianUnitaryOrbit lam) = √2 * (λ_max - λ_min)` (`diam_hermitianUnitaryOrbit`),
- `HasSmallCover (hermitianUnitaryOrbit lam) 9` (`unitaryOrbit_hasSmallCover_nine`),
- and when `lam` has exactly two distinct eigenvalues, `borsukNumber (hermitianUnitaryOrbit lam) = 9`
  is obtained via an explicit affine similarity with `projectorSet`
  (`two_eigenvalue_unitaryOrbit_hasSmallCover_nine`, plus the lower bound from `BorsukCP2Main`).
-/

open scoped Matrix Matrix.Norms.Frobenius BorsukCP2

namespace BorsukCP2

/-- The unitary orbit `{U diag(lam) U* : U ∈ U(3)}` of `3 × 3` Hermitian matrices with
spectrum `lam : Fin 3 → ℝ`. -/
def hermitianUnitaryOrbit (lam : Fin 3 → ℝ) : Set Mat3 :=
  {A : Mat3 | ∃ U : Matrix.unitaryGroup (Fin 3) ℂ,
    A = U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val}

/-- Explicit `3 × 3` complex permutation matrix `P_σ` with `P_σ i j = δ_{i, σ j}`. -/
noncomputable def permMatrix3 (σ : Equiv.Perm (Fin 3)) : Mat3 :=
  fun i j => if i = σ j then 1 else 0

theorem permMatrix3_mem_unitary (σ : Equiv.Perm (Fin 3)) :
    permMatrix3 σ ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [permMatrix3, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro k _ hk
      have hne : i ≠ σ k := fun h => hk (by simp [h])
      simp [hne]
    · simp
  · simp only [hij, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : i = σ k
    · have hjk : j ≠ σ k := fun h => hij (hk.trans h.symm)
      simp [hk, hjk]
    · simp [hk]

theorem hermitianUnitaryOrbit_perm (σ : Equiv.Perm (Fin 3)) (lam : Fin 3 → ℝ) :
    hermitianUnitaryOrbit (lam ∘ σ) = hermitianUnitaryOrbit lam := by
  let P : Mat3 := permMatrix3 σ
  have hP : P ∈ Matrix.unitaryGroup (Fin 3) ℂ := permMatrix3_mem_unitary σ
  let Pu : Matrix.unitaryGroup (Fin 3) ℂ := ⟨P, hP⟩
  have hdiag : P * Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) * star P =
      Matrix.diagonal (Complex.ofReal ∘ lam) := by
    ext i j
    simp only [P, permMatrix3, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Function.comp_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single (σ.symm i)]
      · simp
      · intro k _ hk
        have hne : i ≠ σ k := fun h => hk (by simp [h])
        simp [hne]
      · simp
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : i = σ k
      · have hjk : j ≠ σ k := fun h => hij (hk.trans h.symm)
        simp [hk, hjk]
      · simp [hk]
  have hdiag' : Pᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * P =
      Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) := by
    have h1 := congrArg (fun M : Mat3 => Pᴴ * M * P) hdiag
    have hPP1 : Pᴴ * P = 1 := (Matrix.mem_unitaryGroup_iff').mp hP
    have hPst : star P = Pᴴ := Matrix.star_eq_conjTranspose P
    rw [hPst] at h1
    calc
      Pᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * P
          = Pᴴ * (P * Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) * Pᴴ) * P := h1.symm
      _ = (Pᴴ * P) * Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) * (Pᴴ * P) := by
            simp only [mul_assoc]
      _ = Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) := by
            rw [hPP1, one_mul, mul_one]
  ext A
  constructor
  · rintro ⟨U, rfl⟩
    refine ⟨U * star Pu, ?_⟩
    have hmul : (U * star Pu).val = U.val * Pᴴ := by
      show U.val * star P = U.val * Pᴴ
      rw [Matrix.star_eq_conjTranspose]
    have hst1 : star U.val = U.valᴴ := Matrix.star_eq_conjTranspose U.val
    have hst2 : star (U.val * Pᴴ) = (U.val * Pᴴ)ᴴ := Matrix.star_eq_conjTranspose _
    rw [hmul, hst1, hst2]
    calc
      U.val * Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) * U.valᴴ
          = U.val * (Pᴴ * Matrix.diagonal (Complex.ofReal ∘ lam) * P) * U.valᴴ := by
            rw [hdiag']
      _ = (U.val * Pᴴ) * Matrix.diagonal (Complex.ofReal ∘ lam) * (U.val * Pᴴ)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  · rintro ⟨U, rfl⟩
    refine ⟨U * Pu, ?_⟩
    have hmul : (U * Pu).val = U.val * P := rfl
    have hst1 : star U.val = U.valᴴ := Matrix.star_eq_conjTranspose U.val
    have hst2 : star (U.val * P) = (U.val * P)ᴴ := Matrix.star_eq_conjTranspose _
    rw [hmul, hst1, hst2]
    have hPst : star P = Pᴴ := Matrix.star_eq_conjTranspose P
    calc
      U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * U.valᴴ
          = U.val * (P * Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) * Pᴴ) * U.valᴴ := by
            rw [← hPst, hdiag]
      _ = (U.val * P) * Matrix.diagonal (Complex.ofReal ∘ (lam ∘ σ)) * (U.val * P)ᴴ := by
            simp only [Matrix.conjTranspose_mul, mul_assoc]

theorem exists_perm_antitone_fin3 (lam : Fin 3 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 3),
      (lam ∘ σ) 0 ≥ (lam ∘ σ) 1 ∧ (lam ∘ σ) 1 ≥ (lam ∘ σ) 2 := by
  let a := lam 0
  let b := lam 1
  let c := lam 2
  rcases le_total a b with hab | hba <;> rcases le_total b c with hbc | hcb <;>
    rcases le_total a c with hac | hca
  · exact ⟨Equiv.swap 0 2, by dsimp [Function.comp_def]; simp; exact hbc,
      by dsimp [Function.comp_def]; simp; exact hab⟩
  · exact ⟨Equiv.swap 0 2, by dsimp [Function.comp_def]; simp; exact hbc,
      by dsimp [Function.comp_def]; simp; exact hab⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by dsimp [Function.comp_def]; simp; exact hcb,
      by dsimp [Function.comp_def]; simp; exact hac⟩
  · exact ⟨Equiv.swap 0 1, by dsimp [Function.comp_def]; simp; exact hab,
      by dsimp [Function.comp_def]; simp; exact hca⟩
  · exact ⟨Equiv.swap 1 2 * Equiv.swap 0 1, by dsimp [Function.comp_def]; simp; exact hac,
      by dsimp [Function.comp_def]; simp; exact hba⟩
  · exact ⟨Equiv.swap 1 2, by dsimp [Function.comp_def]; simp; exact hca,
      by dsimp [Function.comp_def]; simp; exact hbc⟩
  · exact ⟨1, by dsimp [Function.comp_def]; simp; exact hba,
      by dsimp [Function.comp_def]; simp; exact hcb⟩
  · exact ⟨1, by dsimp [Function.comp_def]; simp; exact hba,
      by dsimp [Function.comp_def]; simp; exact hcb⟩

theorem isCompact_unitaryGroup_set :
    IsCompact (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) := by
  have hclosed : IsClosed (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) := by
    have heq : (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) =
        {U : Mat3 | U * Uᴴ = 1} ∩ {U : Mat3 | Uᴴ * U = 1} := by
      ext U
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Matrix.mem_unitaryGroup_iff, Set.mem_inter_iff]
      exact ⟨fun h => ⟨h, (Matrix.mem_unitaryGroup_iff').mp ((Matrix.mem_unitaryGroup_iff).mpr h)⟩,
        fun h => h.1⟩
    rw [heq]
    have hc_conj : Continuous (fun U : Mat3 => Uᴴ) := by
      refine continuous_matrix fun i j => ?_
      have hji : Continuous fun U : Mat3 => U j i := by
        change Continuous fun U : Fin 3 → Fin 3 → ℂ => U j i
        exact (continuous_apply i).comp (continuous_apply j)
      exact continuous_star.comp hji
    exact (isClosed_eq (continuous_id.mul hc_conj) continuous_const).inter
      (isClosed_eq (hc_conj.mul continuous_id) continuous_const)
  have hsub : (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) ⊆ Metric.closedBall 0 3 := by
    intro U hU
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    have hsq : ‖U‖ ^ 2 ≤ 3 ^ 2 := by
      have hc : ((‖U‖ ^ 2 : ℝ) : ℂ) = (U * Uᴴ).trace := by
        rw [frobenius_norm_sq, Complex.ofReal_sum]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ => (complex_mul_star_self (U i j)).symm
      rw [h1, Matrix.trace_one, Fintype.card_fin] at hc
      have hre := congrArg Complex.re hc
      norm_num at hre
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)
  exact (isCompact_closedBall (0 : Mat3) 3).of_isClosed_subset hclosed hsub

theorem isCompact_hermitianUnitaryOrbit (lam : Fin 3 → ℝ) :
    IsCompact (hermitianUnitaryOrbit lam) := by
  let D : Mat3 := Matrix.diagonal (Complex.ofReal ∘ lam)
  let f : Mat3 → Mat3 := fun U => U * D * Uᴴ
  have hf : Continuous f := by
    have hc_conj : Continuous (fun U : Mat3 => Uᴴ) := by
      refine continuous_matrix fun i j => ?_
      have hji : Continuous fun U : Mat3 => U j i := by
        change Continuous fun U : Fin 3 → Fin 3 → ℂ => U j i
        exact (continuous_apply i).comp (continuous_apply j)
      exact continuous_star.comp hji
    exact (continuous_id.mul continuous_const).mul hc_conj
  have him : f '' (Matrix.unitaryGroup (Fin 3) ℂ : Set Mat3) = hermitianUnitaryOrbit lam := by
    ext A
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact ⟨⟨U, hU⟩, by simp [f, D, Matrix.star_eq_conjTranspose]⟩
    · rintro ⟨U, rfl⟩
      exact ⟨U.val, U.property, by simp [f, D, Matrix.star_eq_conjTranspose]⟩
  rw [← him]
  exact isCompact_unitaryGroup_set.image hf

/-! ## Frobenius Distance & Doubly Stochastic Trace Formula -/

theorem hermitian_frobenius_norm_sq (A : Mat3) (hA : A.IsHermitian) :
    ‖A‖ ^ 2 = ((A * A).trace).re := by
  have h : ((‖A‖ ^ 2 : ℝ) : ℂ) = (A * A).trace := by
    rw [frobenius_norm_sq, Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij : A j i = star (A i j) := (hA.apply j i).symm
    rw [hij, complex_mul_star_self, norm_star]
  have hre := congrArg Complex.re h
  simpa [-Complex.ofReal_pow] using hre

theorem unitaryOrbit_elem_isHermitian (lam : Fin 3 → ℝ)
    {U : Matrix.unitaryGroup (Fin 3) ℂ} :
    (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.star_eq_conjTranspose, star_star]
  have hdiag : (Matrix.diagonal (Complex.ofReal ∘ lam))ᴴ =
      Matrix.diagonal (Complex.ofReal ∘ lam) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
  rw [hdiag, Matrix.star_eq_conjTranspose, mul_assoc]

theorem unitaryOrbit_trace_sq (lam : Fin 3 → ℝ) (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    let A := U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val
    (A * A).trace = ∑ i : Fin 3, ((lam i ^ 2 : ℝ) : ℂ) := by
  intro A
  let D : Mat3 := Matrix.diagonal (Complex.ofReal ∘ lam)
  have hU1 : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hAA : A * A = U.val * (D * D) * star U.val := by
    dsimp [A, D]
    calc
      (U.val * D * star U.val) * (U.val * D * star U.val)
          = U.val * D * (star U.val * U.val) * D * star U.val := by simp only [mul_assoc]
      _ = U.val * (D * D) * star U.val := by rw [hU1, mul_one]; simp only [mul_assoc]
  rw [hAA, Matrix.trace_mul_comm, ← mul_assoc, hU1, one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

theorem unitaryOrbit_dist_sq (lam : Fin 3 → ℝ) (U V : Matrix.unitaryGroup (Fin 3) ℂ) :
    let A := U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val
    let B := V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val
    let Q := star U.val * V.val
    dist A B ^ 2 =
      2 * (∑ i : Fin 3, lam i ^ 2) -
      2 * ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * ‖Q i j‖ ^ 2 := by
  intro A B Q
  have hA : A.IsHermitian := unitaryOrbit_elem_isHermitian lam
  have hB : B.IsHermitian := unitaryOrbit_elem_isHermitian lam
  have hAB_herm : (A - B).IsHermitian := hA.sub hB
  rw [dist_eq_norm, hermitian_frobenius_norm_sq (A - B) hAB_herm]
  have hsub : (A - B) * (A - B) = A * A + B * B - A * B - B * A := by
    noncomm_ring
  rw [hsub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_mul_comm B A, unitaryOrbit_trace_sq lam U, unitaryOrbit_trace_sq lam V]
  let D : Mat3 := Matrix.diagonal (Complex.ofReal ∘ lam)
  have hAB_tr : (A * B).trace =
      ∑ i : Fin 3, ∑ j : Fin 3, ((lam i * lam j * ‖Q i j‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : A * B = U.val * (D * Q * D * star Q) * star U.val := by
      dsimp [A, B]
      have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
      have hsq : star Q = star V.val * U.val := by
        simp [Q, star_mul]
      calc
        (U.val * D * star U.val) * (V.val * D * star V.val)
            = (U.val * D * star U.val) * (V.val * D * (star V.val * 1)) := by rw [mul_one]
        _ = (U.val * D * star U.val) * (V.val * D * (star V.val * (U.val * star U.val))) := by
              rw [hUU]
        _ = U.val * (D * Q * D * star Q) * star U.val := by
              rw [hsq]; dsimp [Q]; simp only [mul_assoc]
    rw [h1, Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self U, one_mul]
    have hDQD : D * Q * D = Matrix.of fun i j => (lam i : ℂ) * Q i j * (lam j : ℂ) := by
      ext i j
      simp only [D, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply, Function.comp_apply,
        ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    rw [hDQD]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hQ : Q i j * star (Q i j) = ((‖Q i j‖ ^ 2 : ℝ) : ℂ) :=
      complex_mul_star_self (Q i j)
    have hstQ : (star Q) j i = star (Q i j) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
    rw [hstQ]
    calc
      (lam i : ℂ) * Q i j * (lam j : ℂ) * star (Q i j)
          = (lam i : ℂ) * (lam j : ℂ) * (Q i j * star (Q i j)) := by ring
      _ = ((lam i * lam j * ‖Q i j‖ ^ 2 : ℝ) : ℂ) := by
          rw [hQ]; push_cast; ring
  rw [hAB_tr]
  simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, Complex.ofReal_re]
  ring

theorem unitary_doubly_stochastic (Q : Matrix.unitaryGroup (Fin 3) ℂ) :
    (∀ i : Fin 3, ∑ j : Fin 3, ‖Q.val i j‖ ^ 2 = 1) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, ‖Q.val i j‖ ^ 2 = 1) := by
  have h1 : Q.val * star Q.val = 1 := Unitary.coe_mul_star_self Q
  have h2 : star Q.val * Q.val = 1 := Unitary.coe_star_mul_self Q
  constructor
  · intro i
    have hi := congrArg Complex.re (congrFun (congrFun h1 i) i)
    have hsum : ((Q.val * star Q.val) i i).re = ∑ j : Fin 3, ‖Q.val i j‖ ^ 2 := by
      have hc : (Q.val * star Q.val) i i = ∑ j : Fin 3, ((‖Q.val i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact complex_mul_star_self (Q.val i j)
      rw [hc, Complex.re_sum]
      simp only [Complex.ofReal_re]
    rw [hsum] at hi
    simpa using hi
  · intro j
    have hj := congrArg Complex.re (congrFun (congrFun h2 j) j)
    have hsum : ((star Q.val * Q.val) j j).re = ∑ i : Fin 3, ‖Q.val i j‖ ^ 2 := by
      have hc : (star Q.val * Q.val) j j = ∑ i : Fin 3, ((‖Q.val i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm]
        exact complex_mul_star_self (Q.val i j)
      rw [hc, Complex.re_sum]
      simp only [Complex.ofReal_re]
    rw [hsum] at hj
    simpa using hj

theorem doubly_stochastic_rearrangement (lam : Fin 3 → ℝ) (W : Fin 3 → Fin 3 → ℝ)
    (hrow : ∀ i : Fin 3, ∑ j : Fin 3, W i j = 1)
    (hcol : ∀ j : Fin 3, ∑ i : Fin 3, W i j = 1) :
    ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * W i j -
      (2 * lam 0 * lam 2 + lam 1 ^ 2) =
      (lam 0 - lam 1) ^ 2 * W 0 0 + (lam 1 - lam 2) ^ 2 * W 2 2 +
      (lam 0 - lam 1) * (lam 1 - lam 2) * ((1 - W 0 2) + (1 - W 2 0)) := by
  have hr0 : W 0 2 = 1 - W 0 0 - W 0 1 := by linarith [Fin.sum_univ_three (W 0), hrow 0]
  have hr1 : W 1 2 = 1 - W 1 0 - W 1 1 := by linarith [Fin.sum_univ_three (W 1), hrow 1]
  have hc0 : W 2 0 = 1 - W 0 0 - W 1 0 := by
    linarith [Fin.sum_univ_three (fun i => W i 0), hcol 0]
  have hc1 : W 2 1 = 1 - W 0 1 - W 1 1 := by
    linarith [Fin.sum_univ_three (fun i => W i 1), hcol 1]
  have hr2 : W 2 2 = W 0 0 + W 0 1 + W 1 0 + W 1 1 - 1 := by
    linarith [Fin.sum_univ_three (W 2), hrow 2, hc0, hc1]
  simp_rw [Fin.sum_univ_three]
  rw [hr0, hr1, hc0, hc1, hr2]
  ring

theorem diam_hermitianUnitaryOrbit_antitone (lam : Fin 3 → ℝ)
    (h01 : lam 0 ≥ lam 1) (h12 : lam 1 ≥ lam 2) :
    Metric.diam (hermitianUnitaryOrbit lam) = Real.sqrt 2 * (lam 0 - lam 2) := by
  have h02 : 0 ≤ lam 0 - lam 2 := by linarith
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg 2) h02)
    rintro _ ⟨U, rfl⟩ _ ⟨V, rfl⟩
    let Q : Matrix.unitaryGroup (Fin 3) ℂ := star U * V
    have hd := unitaryOrbit_dist_sq lam U V
    have hQeq : star U.val * V.val = Q.val := rfl
    have ⟨hrow, hcol⟩ := unitary_doubly_stochastic Q
    let W : Fin 3 → Fin 3 → ℝ := fun i j => ‖Q.val i j‖ ^ 2
    have hrearr := doubly_stochastic_rearrangement lam W hrow hcol
    have hW00 : 0 ≤ W 0 0 := sq_nonneg _
    have hW22 : 0 ≤ W 2 2 := sq_nonneg _
    have hW02 : W 0 2 ≤ 1 := by
      have h := Finset.single_le_sum (fun j _ => sq_nonneg ‖Q.val 0 j‖) (Finset.mem_univ (2 : Fin 3))
      linarith [hrow 0]
    have hW20 : W 2 0 ≤ 1 := by
      have h := Finset.single_le_sum (fun i _ => sq_nonneg ‖Q.val i 0‖) (Finset.mem_univ (2 : Fin 3))
      linarith [hcol 0]
    have hrhs : 0 ≤ (lam 0 - lam 1) ^ 2 * W 0 0 + (lam 1 - lam 2) ^ 2 * W 2 2 +
        (lam 0 - lam 1) * (lam 1 - lam 2) * ((1 - W 0 2) + (1 - W 2 0)) := by
      have h1 : 0 ≤ (lam 0 - lam 1) ^ 2 * W 0 0 := mul_nonneg (sq_nonneg _) hW00
      have h2 : 0 ≤ (lam 1 - lam 2) ^ 2 * W 2 2 := mul_nonneg (sq_nonneg _) hW22
      have h3 : 0 ≤ (lam 0 - lam 1) * (lam 1 - lam 2) * ((1 - W 0 2) + (1 - W 2 0)) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr h01) (sub_nonneg.mpr h12)) (by linarith)
      linarith
    have htr_lb : 2 * lam 0 * lam 2 + lam 1 ^ 2 ≤ ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * W i j := by
      linarith
    have hsq_le : dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
        (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 ≤
        (Real.sqrt 2 * (lam 0 - lam 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hd_w : dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
          (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 =
          2 * (∑ i : Fin 3, lam i ^ 2) - 2 * ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * W i j := by
        simpa [W, hQeq] using hd
      have hd' : dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
          (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 ≤
          2 * (∑ i : Fin 3, lam i ^ 2) - 2 * (2 * lam 0 * lam 2 + lam 1 ^ 2) := by
        linarith only [hd_w, htr_lb]
      rw [Fin.sum_univ_three] at hd'
      linarith only [hd']
    have hs := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) h02)] at hs
    exact hs
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let Vmat : Mat3 := permMatrix3 σ
    have hV : Vmat ∈ Matrix.unitaryGroup (Fin 3) ℂ := permMatrix3_mem_unitary σ
    let U : Matrix.unitaryGroup (Fin 3) ℂ := 1
    let V : Matrix.unitaryGroup (Fin 3) ℂ := ⟨Vmat, hV⟩
    have hd := unitaryOrbit_dist_sq lam U V
    have hQ : (star U.val * V.val) = Vmat := by simp [U, V]
    have hW_vals :
        ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * ‖(star U.val * V.val) i j‖ ^ 2 =
          2 * lam 0 * lam 2 + lam 1 ^ 2 := by
      rw [hQ]
      have hs0 : σ 0 = 2 := by decide
      have hs1 : σ 1 = 1 := by decide
      have hs2 : σ 2 = 0 := by decide
      simp [Fin.sum_univ_three, Vmat, permMatrix3, hs0, hs1, hs2]
      ring
    have hdist_eq :
        dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
          (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) =
          Real.sqrt 2 * (lam 0 - lam 2) := by
      have hsq :
          dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
            (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 =
            (Real.sqrt 2 * (lam 0 - lam 2)) ^ 2 := by
        rw [hd, hW_vals, Fin.sum_univ_three, mul_pow, Real.sq_sqrt (by norm_num)]
        ring
      have hs := congrArg Real.sqrt hsq
      rw [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) h02)] at hs
      exact hs
    rw [← hdist_eq]
    exact Metric.dist_le_diam_of_mem (isCompact_hermitianUnitaryOrbit lam).isBounded
      ⟨U, rfl⟩ ⟨V, rfl⟩

/-! ## Strict-Spectrum Pullback & Two-Eigenvalue Similarity -/

/-- Polynomial projector onto the top eigenspace when `λ₀ > λ₁ > λ₂`. -/
noncomputable def topEigenProjector (lam : Fin 3 → ℝ) (A : Mat3) : Mat3 :=
  (((lam 0 - lam 1) * (lam 0 - lam 2) : ℝ) : ℂ)⁻¹ •
    ((A - (lam 1 : ℂ) • 1) * (A - (lam 2 : ℂ) • 1))

theorem continuous_topEigenProjector (lam : Fin 3 → ℝ) :
    Continuous (topEigenProjector lam) := by
  unfold topEigenProjector
  refine Continuous.smul
    (continuous_const : Continuous fun _ : Mat3 =>
      (((lam 0 - lam 1) * (lam 0 - lam 2) : ℝ) : ℂ)⁻¹) ?_
  exact ((continuous_id : Continuous (fun A : Mat3 => A)).sub continuous_const).mul
    ((continuous_id : Continuous (fun A : Mat3 => A)).sub continuous_const)

theorem topEigenProjector_orbit (lam : Fin 3 → ℝ) (h01 : lam 1 < lam 0) (h12 : lam 2 < lam 1)
    (U : Matrix.unitaryGroup (Fin 3) ℂ) :
    topEigenProjector lam (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val) =
      projector (WithLp.toLp 2 fun i => U.val i 0) := by
  let D : Mat3 := Matrix.diagonal (Complex.ofReal ∘ lam)
  let A : Mat3 := U.val * D * star U.val
  have hU1 : star U.val * U.val = 1 := Unitary.coe_star_mul_self U
  have hU2 : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
  have hsub : ∀ μ : ℝ, A - (μ : ℂ) • 1 =
      U.val * Matrix.diagonal (fun i => ((lam i - μ : ℝ) : ℂ)) * star U.val := fun μ => by
    have hid : (μ : ℂ) • (1 : Mat3) = U.val * Matrix.diagonal (fun _ => (μ : ℂ)) * star U.val := by
      have hdm : Matrix.diagonal (fun _ : Fin 3 => (μ : ℂ)) = (μ : ℂ) • (1 : Mat3) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdm, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU2]
    rw [hid]
    dsimp [A, D]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hprod :
      (A - (lam 1 : ℂ) • 1) * (A - (lam 2 : ℂ) • 1) =
        U.val *
          (Matrix.diagonal (fun i => ((lam i - lam 1 : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((lam i - lam 2 : ℝ) : ℂ))) *
          star U.val := by
    rw [hsub (lam 1), hsub (lam 2)]
    calc
      (U.val * Matrix.diagonal (fun i => ((lam i - lam 1 : ℝ) : ℂ)) * star U.val) *
          (U.val * Matrix.diagonal (fun i => ((lam i - lam 2 : ℝ) : ℂ)) * star U.val)
          = U.val * Matrix.diagonal (fun i => ((lam i - lam 1 : ℝ) : ℂ)) *
              (star U.val * U.val) *
              Matrix.diagonal (fun i => ((lam i - lam 2 : ℝ) : ℂ)) * star U.val := by
            simp only [mul_assoc]
      _ = _ := by rw [hU1, mul_one]; simp only [mul_assoc]
  have hden : ((lam 0 - lam 1) * (lam 0 - lam 2) : ℝ) ≠ 0 := by nlinarith
  have hdiag_e0 :
      (((lam 0 - lam 1) * (lam 0 - lam 2) : ℝ) : ℂ)⁻¹ •
        (Matrix.diagonal (fun i => ((lam i - lam 1 : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => ((lam i - lam 2 : ℝ) : ℂ))) =
        Matrix.diagonal (fun i => if i = 0 then (1 : ℂ) else 0) := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp
    have h10 : (lam 0 : ℂ) - (lam 1 : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h01.ne'
    have h20 : (lam 0 : ℂ) - (lam 2 : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]; linarith
    field_simp [h10, h20]
  rw [topEigenProjector, hprod, ← smul_mul_assoc, ← mul_smul_comm, hdiag_e0]
  ext i j
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, projector_apply]

theorem norm_col_unitary (U : Matrix.unitaryGroup (Fin 3) ℂ) (k : Fin 3) :
    ‖WithLp.toLp 2 (fun i => U.val i k)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3]
  have hcol := (unitary_doubly_stochastic U).2 k
  simpa using hcol

theorem strict_orbit_hasSmallCover_nine (lam : Fin 3 → ℝ)
    (h01 : lam 1 < lam 0) (h12 : lam 2 < lam 1) :
    HasSmallCover (hermitianUnitaryOrbit lam) 9 := by
  let cap9 : Fin 9 → Set Mat3 := fun k =>
    let jr := finProdFinEquiv.symm k
    closedCap jr.1 jr.2
  let D : Fin 9 → Set Mat3 := fun k =>
    {A ∈ hermitianUnitaryOrbit lam | topEigenProjector lam A ∈ cap9 k}
  have hD_compact : ∀ k, IsCompact (D k) := fun k => by
    have hc : IsClosed {A : Mat3 | topEigenProjector lam A ∈ cap9 k} :=
      (isClosed_closedCap _ _).preimage (continuous_topEigenProjector lam)
    exact (isCompact_hermitianUnitaryOrbit lam).of_isClosed_subset
      ((isCompact_hermitianUnitaryOrbit lam).isClosed.inter hc) fun _ h => h.1
  refine ⟨D, fun _ _ h => h.1, ?_, ?_⟩
  · rintro A ⟨U, rfl⟩
    let u0 : Vec3 := WithLp.toLp 2 fun i => U.val i 0
    have hu0 : ‖u0‖ = 1 := norm_col_unitary U 0
    obtain ⟨j, r, hjr⟩ := exists_capScore_gt_tau hu0
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (j, r), ⟨⟨U, rfl⟩, ?_⟩⟩
    dsimp [cap9]
    rw [finProdFinEquiv.symm_apply_apply, topEigenProjector_orbit lam h01 h12 U]
    exact (mem_closedCap_projector_iff j r hu0).mpr hjr.le
  · intro k
    have hdiam_orbit : Metric.diam (hermitianUnitaryOrbit lam) = Real.sqrt 2 * (lam 0 - lam 2) :=
      diam_hermitianUnitaryOrbit_antitone lam h01.le h12.le
    have hdiam_pos : 0 < Metric.diam (hermitianUnitaryOrbit lam) := by
      rw [hdiam_orbit]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (by linarith)
    apply compact_diam_lt (hD_compact k) hdiam_pos
    rintro _ ⟨⟨U, rfl⟩, hA⟩ _ ⟨⟨V, rfl⟩, hB⟩
    rw [topEigenProjector_orbit lam h01 h12 U] at hA
    rw [topEigenProjector_orbit lam h01 h12 V] at hB
    let u0 : Vec3 := WithLp.toLp 2 fun i => U.val i 0
    let v0 : Vec3 := WithLp.toLp 2 fun i => V.val i 0
    have hu0 : ‖u0‖ = 1 := norm_col_unitary U 0
    have hv0 : ‖v0‖ = 1 := norm_col_unitary V 0
    have hcap_dist : dist (projector u0) (projector v0) ≤ Real.sqrt (2 - 2 / 20000 ^ 2) := by
      have hb := Metric.dist_le_diam_of_mem (isCompact_closedCap _ _).isBounded hA hB
      exact hb.trans (closedCap_diam_le _ _)
    have hW00_pos : 0 < ‖(star U.val * V.val) 0 0‖ ^ 2 := by
      have hsq : dist (projector u0) (projector v0) ^ 2 ≤ 2 - 2 / 20000 ^ 2 := by
        have h1 : dist (projector u0) (projector v0) ^ 2 ≤
            Real.sqrt (2 - 2 / 20000 ^ 2) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hcap_dist 2
        rwa [Real.sq_sqrt (by norm_num)] at h1
      rw [projector_dist_sq hu0 hv0] at hsq
      have hQ00 : ‖⟪u0, v0⟫‖ = ‖(star U.val * V.val) 0 0‖ := by
        congr 1
        simp [u0, v0, inner_vec3_eq, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply]
      rw [← hQ00]
      linarith
    let Q : Matrix.unitaryGroup (Fin 3) ℂ := star U * V
    have hd := unitaryOrbit_dist_sq lam U V
    have hQeq : star U.val * V.val = Q.val := rfl
    have ⟨hrow, hcol⟩ := unitary_doubly_stochastic Q
    let W : Fin 3 → Fin 3 → ℝ := fun i j => ‖Q.val i j‖ ^ 2
    have hrearr := doubly_stochastic_rearrangement lam W hrow hcol
    have hW02 : W 0 2 ≤ 1 := by
      have h := Finset.single_le_sum (fun j _ => sq_nonneg ‖Q.val 0 j‖) (Finset.mem_univ (2 : Fin 3))
      linarith [hrow 0]
    have hW20 : W 2 0 ≤ 1 := by
      have h := Finset.single_le_sum (fun i _ => sq_nonneg ‖Q.val i 0‖) (Finset.mem_univ (2 : Fin 3))
      linarith [hcol 0]
    have hW00_eq : W 0 0 = ‖(star U.val * V.val) 0 0‖ ^ 2 := rfl
    have hgap : 0 < (lam 0 - lam 1) ^ 2 * W 0 0 :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr h01)) (hW00_eq ▸ hW00_pos)
    have h2 : 0 ≤ (lam 1 - lam 2) ^ 2 * W 2 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h3 : 0 ≤ (lam 0 - lam 1) * (lam 1 - lam 2) * ((1 - W 0 2) + (1 - W 2 0)) :=
      mul_nonneg (mul_nonneg (sub_pos.mpr h01).le (sub_pos.mpr h12).le) (by linarith)
    have htr_gt : 2 * lam 0 * lam 2 + lam 1 ^ 2 <
        ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * W i j := by
      linarith
    have hdist_sq_lt :
        dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
          (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 <
          Metric.diam (hermitianUnitaryOrbit lam) ^ 2 := by
      rw [hdiam_orbit, mul_pow, Real.sq_sqrt (by norm_num)]
      have hd_w : dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
          (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 =
          2 * (∑ i : Fin 3, lam i ^ 2) - 2 * ∑ i : Fin 3, ∑ j : Fin 3, lam i * lam j * W i j := by
        simpa [W, hQeq] using hd
      have h1 :
          dist (U.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star U.val)
            (V.val * Matrix.diagonal (Complex.ofReal ∘ lam) * star V.val) ^ 2 <
            2 * (∑ i : Fin 3, lam i ^ 2) - 2 * (2 * lam 0 * lam 2 + lam 1 ^ 2) := by
        linarith only [hd_w, htr_gt]
      rw [Fin.sum_univ_three] at h1
      linarith only [h1]
    by_contra hge
    have hge' := not_lt.mp hge
    have hsq := pow_le_pow_left₀ (by rw [hdiam_orbit]; exact mul_nonneg (Real.sqrt_nonneg 2) (by linarith)) hge' 2
    linarith

theorem affine_similarity_orbit_two_eigs (lam : Fin 3 → ℝ)
    (_h01 : lam 0 ≥ lam 1) (_h12 : lam 1 ≥ lam 2) (hcase : lam 0 = lam 1 ∨ lam 1 = lam 2)
    (hne : lam 0 ≠ lam 2) :
    ∃ (c μ : ℝ), c ≠ 0 ∧
      hermitianUnitaryOrbit lam = (fun P : Mat3 => (c : ℂ) • P + (μ : ℂ) • 1) '' projectorSet := by
  have him_unitary : ∀ U : Matrix.unitaryGroup (Fin 3) ℂ, ∀ k : Fin 3,
      U.val * Matrix.diagonal (fun i : Fin 3 => if i = k then (1 : ℂ) else 0) * star U.val =
        projector (WithLp.toLp 2 fun i => U.val i k) := fun U k => by
    ext i j
    fin_cases k <;>
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, projector_apply]
  have hcol_surj : ∀ x : Vec3, ‖x‖ = 1 →
      ∃ U : Matrix.unitaryGroup (Fin 3) ℂ, WithLp.toLp 2 (fun i => U.val i 0) = x := by
    intro x hx
    let S : Submodule ℂ Vec3 := Submodule.span ℂ {x}
    have hx_mem : x ∈ S := Submodule.subset_span (Set.mem_singleton x)
    have hfin : Module.finrank ℂ S = 1 := by
      rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hx]; norm_num))]
    have hfin_orth : Module.finrank ℂ Sᗮ = 2 := by
      have hadd := Submodule.finrank_add_finrank_orthogonal S
      have htot : Module.finrank ℂ Vec3 = 3 := by simp
      omega
    let bS := stdOrthonormalBasis ℂ Sᗮ
    have hcard : Fintype.card (Fin (Module.finrank ℂ Sᗮ)) = Fintype.card (Fin 2) := by
      simp [hfin_orth]
    let b2 : OrthonormalBasis (Fin 2) ℂ Sᗮ := bS.reindex (Fintype.equivOfCardEq hcard)
    let f : Fin 3 → Vec3 := ![x, (b2 0 : Vec3), (b2 1 : Vec3)]
    have hf_orth : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp [f]
      · simp [inner_self_eq_norm_sq_to_K, hx]
      · exact Submodule.inner_right_of_mem_orthogonal hx_mem (b2 0).property
      · exact Submodule.inner_right_of_mem_orthogonal hx_mem (b2 1).property
      · have h := Submodule.inner_right_of_mem_orthogonal hx_mem (b2 0).property
        rw [← inner_conj_symm, h, map_zero]
      · have h : ‖(b2 0 : Vec3)‖ = 1 := b2.orthonormal.1 (0 : Fin 2)
        change ⟪(b2 0 : Vec3), (b2 0 : Vec3)⟫ = 1
        rw [inner_self_eq_norm_sq_to_K, h]
        norm_num
      · exact b2.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
      · have h := Submodule.inner_right_of_mem_orthogonal hx_mem (b2 1).property
        rw [← inner_conj_symm, h, map_zero]
      · exact b2.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
      · have h : ‖(b2 1 : Vec3)‖ = 1 := b2.orthonormal.1 (1 : Fin 2)
        change ⟪(b2 1 : Vec3), (b2 1 : Vec3)⟫ = 1
        rw [inner_self_eq_norm_sq_to_K, h]
        norm_num
    let ob : OrthonormalBasis (Fin 3) ℂ Vec3 :=
      OrthonormalBasis.mk hf_orth (by
        have hsp : Submodule.span ℂ (Set.range f) = ⊤ :=
          (hf_orth.linearIndependent).span_eq_top_of_card_eq_finrank (by simp)
        exact hsp.ge)
    let Umat : Mat3 :=
      (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.toMatrix ob.toBasis
    have hU : Umat ∈ Matrix.unitaryGroup (Fin 3) ℂ :=
      (EuclideanSpace.basisFun (Fin 3) ℂ).toMatrix_orthonormalBasis_mem_unitary ob
    refine ⟨⟨Umat, hU⟩, ?_⟩
    ext i
    change ((EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.repr (ob.toBasis 0)) i = x.ofLp i
    simp [ob, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_mk, f,
      EuclideanSpace.basisFun_repr]
  rcases hcase with h01_eq | h12_eq
  · refine ⟨lam 2 - lam 0, lam 0, sub_ne_zero.mpr hne.symm, ?_⟩
    ext A
    constructor
    · rintro ⟨U, rfl⟩
      have hdiag : Matrix.diagonal (Complex.ofReal ∘ lam) =
          ((lam 2 - lam 0 : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin 3 => if i = 2 then (1 : ℂ) else 0) +
          (lam 0 : ℂ) • (1 : Mat3) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01_eq]
      have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, him_unitary U 2]
      exact ⟨projector (WithLp.toLp 2 fun i => U.val i 2),
        ⟨WithLp.toLp 2 fun i => U.val i 2, norm_col_unitary U 2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨U, hU⟩ := hcol_surj x hx
      let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
      let Pσ : Mat3 := permMatrix3 σ
      have hPσ : Pσ ∈ Matrix.unitaryGroup (Fin 3) ℂ := permMatrix3_mem_unitary σ
      let V : Matrix.unitaryGroup (Fin 3) ℂ := U * ⟨Pσ, hPσ⟩
      refine ⟨V, ?_⟩
      have hVcol : WithLp.toLp 2 (fun i => V.val i 2) = x := by
        rw [← hU]
        ext i
        have hs2 : σ 2 = 0 := by decide
        have hVmul : V.val = U.val * Pσ := rfl
        rw [PiLp.toLp_apply, PiLp.toLp_apply, hVmul, Matrix.mul_apply, Fin.sum_univ_three]
        simp [Pσ, permMatrix3, hs2]
      have hdiag : Matrix.diagonal (Complex.ofReal ∘ lam) =
          ((lam 2 - lam 0 : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin 3 => if i = 2 then (1 : ℂ) else 0) +
          (lam 0 : ℂ) • (1 : Mat3) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01_eq]
      have hVV : V.val * star V.val = 1 := Unitary.coe_mul_star_self V
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV, him_unitary V 2, hVcol]
  · refine ⟨lam 0 - lam 2, lam 2, sub_ne_zero.mpr hne, ?_⟩
    ext A
    constructor
    · rintro ⟨U, rfl⟩
      have hdiag : Matrix.diagonal (Complex.ofReal ∘ lam) =
          ((lam 0 - lam 2 : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0) +
          (lam 2 : ℂ) • (1 : Mat3) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h12_eq]
      have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, him_unitary U 0]
      exact ⟨projector (WithLp.toLp 2 fun i => U.val i 0),
        ⟨WithLp.toLp 2 fun i => U.val i 0, norm_col_unitary U 0, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨U, hU⟩ := hcol_surj x hx
      refine ⟨U, ?_⟩
      have hdiag : Matrix.diagonal (Complex.ofReal ∘ lam) =
          ((lam 0 - lam 2 : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin 3 => if i = 0 then (1 : ℂ) else 0) +
          (lam 2 : ℂ) • (1 : Mat3) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h12_eq]
      have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
      rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, him_unitary U 0, hU]

theorem affine_similarity_dist {c μ : ℝ} (A B : Mat3) :
    dist ((c : ℂ) • A + (μ : ℂ) • 1) ((c : ℂ) • B + (μ : ℂ) • 1) = |c| * dist A B := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : (c : ℂ) • A + (μ : ℂ) • 1 - ((c : ℂ) • B + (μ : ℂ) • 1) = (c : ℂ) • (A - B) := by
    rw [smul_sub]; abel
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs]

theorem affine_similarity_diam {c μ : ℝ} (hc : c ≠ 0) {S : Set Mat3}
    (hS : Bornology.IsBounded S) :
    Metric.diam ((fun P : Mat3 => (c : ℂ) • P + (μ : ℂ) • 1) '' S) = |c| * Metric.diam S := by
  let f : Mat3 → Mat3 := fun P => (c : ℂ) • P + (μ : ℂ) • 1
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hfb : Bornology.IsBounded (f '' S) := by
    obtain ⟨R, hR⟩ := hS.subset_closedBall (0 : Mat3)
    refine (Metric.isBounded_closedBall (x := f 0) (r := |c| * R)).subset ?_
    rintro _ ⟨P, hP, rfl⟩
    rw [Metric.mem_closedBall, affine_similarity_dist]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hR hP)) (abs_nonneg c)
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (mul_nonneg (abs_nonneg c) Metric.diam_nonneg)
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
    rw [affine_similarity_dist]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hS hP hQ) (abs_nonneg c)
  · rw [← le_div_iff₀' hc_pos]
    apply Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hc_pos.le)
    intro P hP Q hQ
    rw [le_div_iff₀' hc_pos, ← affine_similarity_dist]
    exact Metric.dist_le_diam_of_mem hfb ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩

theorem affine_similarity_hasSmallCover_iff {c μ : ℝ} (hc : c ≠ 0) {X : Set Mat3}
    (hX : Bornology.IsBounded X) (m : ℕ) :
    HasSmallCover ((fun P : Mat3 => (c : ℂ) • P + (μ : ℂ) • 1) '' X) m ↔ HasSmallCover X m := by
  let f : Mat3 → Mat3 := fun P => (c : ℂ) • P + (μ : ℂ) • 1
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  constructor
  · rintro ⟨C, hCX, hcov, hdiam⟩
    let D : Fin m → Set Mat3 := fun i => {P ∈ X | f P ∈ C i}
    have him : ∀ i, f '' D i = C i := fun i => by
      ext M
      constructor
      · rintro ⟨P, hP, rfl⟩; exact hP.2
      · intro hM
        obtain ⟨P, hP, rfl⟩ := hCX i hM
        exact ⟨P, ⟨hP, hM⟩, rfl⟩
    refine ⟨D, fun _ _ h => h.1, ?_, ?_⟩
    · intro P hP
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ⟨P, hP, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨i, hP, hi⟩
    · intro i
      have hDi : Bornology.IsBounded (D i) := hX.subset fun _ h => h.1
      have h1 := affine_similarity_diam hc (μ := μ) hDi
      have h2 := affine_similarity_diam hc (μ := μ) hX
      rw [him i] at h1
      have hlt : |c| * Metric.diam (D i) < |c| * Metric.diam X := by
        rw [← h1, ← h2]
        exact hdiam i
      exact lt_of_mul_lt_mul_left hlt hc_pos.le
  · rintro ⟨C, hCX, hcov, hdiam⟩
    refine ⟨fun i => f '' C i, ?_, ?_, ?_⟩
    · rintro i M ⟨P, hP, rfl⟩
      exact ⟨P, hCX i hP, rfl⟩
    · rintro _ ⟨P, hP, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hP)
      exact Set.mem_iUnion.mpr ⟨i, P, hi, rfl⟩
    · intro i
      have hCi : Bornology.IsBounded (C i) := hX.subset (hCX i)
      rw [affine_similarity_diam hc hCi, affine_similarity_diam hc hX]
      exact mul_lt_mul_of_pos_left (hdiam i) hc_pos

/-- Every nonconstant real spectrum `lam : Fin 3 → ℝ` yields a 9-piece smaller-diameter
covering of `hermitianUnitaryOrbit lam`. -/
theorem unitaryOrbit_hasSmallCover_nine (lam : Fin 3 → ℝ)
    (hnonconst : ∃ i j : Fin 3, lam i ≠ lam j) :
    HasSmallCover (hermitianUnitaryOrbit lam) 9 := by
  obtain ⟨σ, h01, h12⟩ := exists_perm_antitone_fin3 lam
  rw [← hermitianUnitaryOrbit_perm σ lam]
  let μ := lam ∘ σ
  change μ 0 ≥ μ 1 at h01
  change μ 1 ≥ μ 2 at h12
  have hne : μ 0 ≠ μ 2 := by
    obtain ⟨i, j, hij⟩ := hnonconst
    intro h02
    have hconst : ∀ k : Fin 3, μ k = μ 0 := fun k => by
      have hk0 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hk0 with rfl | rfl | rfl <;> linarith
    have hi : μ (σ.symm i) = μ 0 := hconst _
    have hj : μ (σ.symm j) = μ 0 := hconst _
    simp only [μ, Function.comp_apply, Equiv.apply_symm_apply] at hi hj
    exact hij (hi.trans hj.symm)
  by_cases hlt01 : μ 1 < μ 0
  · by_cases hlt12 : μ 2 < μ 1
    · exact strict_orbit_hasSmallCover_nine μ hlt01 hlt12
    · have heq12 : μ 1 = μ 2 := le_antisymm (not_lt.mp hlt12) h12
      obtain ⟨c, ν, hc, him⟩ := affine_similarity_orbit_two_eigs μ h01 h12 (Or.inr heq12) hne
      rw [him, affine_similarity_hasSmallCover_iff hc isCompact_projectorSet.isBounded]
      exact hasSmallCover_nine
  · have heq01 : μ 0 = μ 1 := le_antisymm (not_lt.mp hlt01) h01
    obtain ⟨c, ν, hc, him⟩ := affine_similarity_orbit_two_eigs μ h01 h12 (Or.inl heq01) hne
    rw [him, affine_similarity_hasSmallCover_iff hc isCompact_projectorSet.isBounded]
    exact hasSmallCover_nine

/-- For a spectrum with exactly two distinct eigenvalues, `hermitianUnitaryOrbit lam`
is affinely similar to `projectorSet`, so `m`-coverings transfer identically. -/
theorem two_eigenvalue_unitaryOrbit_hasSmallCover_iff (lam : Fin 3 → ℝ)
    (h01 : lam 0 ≥ lam 1) (h12 : lam 1 ≥ lam 2)
    (htwo : lam 0 = lam 1 ∨ lam 1 = lam 2) (hne : lam 0 ≠ lam 2) (m : ℕ) :
    HasSmallCover (hermitianUnitaryOrbit lam) m ↔ HasSmallCover projectorSet m := by
  obtain ⟨c, μ, hc, him⟩ := affine_similarity_orbit_two_eigs lam h01 h12 htwo hne
  rw [him]
  exact affine_similarity_hasSmallCover_iff hc isCompact_projectorSet.isBounded m

end BorsukCP2
