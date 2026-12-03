import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Complex Projective Plane Rank-One Projector Model

This module defines the compact set `X = {P_x = x x* : x ∈ ℂ³, ‖x‖₂ = 1}` of
rank-one orthogonal projectors in the 8-dimensional real affine space of
trace-one `3 × 3` complex Hermitian matrices equipped with the Frobenius metric,
together with:
- the Frobenius distance formula `‖P_x - P_y‖_F² = 2 - 2 |⟨x, y⟩|²` and `diam(X) = √2`,
- intrinsic and ambient covering predicates `HasSmallCover` / `HasAmbientSmallCover`
  (explicitly guarding against Mathlib's `Metric.diam Set.univ = 0` convention) and
  `borsukNumber`,
- the explicit isometric identification `traceOneHermCoords8 : Mat3 → EuclideanSpace ℝ (Fin 8)`
  showing `X` embeds isometrically into `ℝ⁸` with identical Borsuk number.
-/

open scoped Matrix Matrix.Norms.Frobenius

namespace BorsukCP2

scoped[BorsukCP2] notation "⟪" x ", " y "⟫" => inner ℂ x y
open scoped BorsukCP2

abbrev Vec3 := EuclideanSpace ℂ (Fin 3)
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
abbrev Vec8 := EuclideanSpace ℝ (Fin 8)

theorem complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← starRingEnd_apply, RCLike.mul_conj]
  simp

theorem complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

/-- Rank-one orthogonal projector `P_x = x x*` associated to `x ∈ ℂ³`. -/
def projector (x : Vec3) : Mat3 :=
  fun i j => x i * star (x j)

/-- The compact set `X ⊆ M₃(ℂ)` of all rank-one projectors onto lines in `ℂ³`. -/
def projectorSet : Set Mat3 :=
  projector '' {x : Vec3 | ‖x‖ = 1}

/-- The 8-dimensional real affine space of trace-one `3 × 3` Hermitian matrices. -/
def traceOneHermitian : Set Mat3 :=
  {A : Mat3 | A.IsHermitian ∧ A.trace = 1}

@[simp]
theorem projector_apply (x : Vec3) (i j : Fin 3) :
    projector x i j = x i * star (x j) := rfl

theorem projector_smul_unit {c : ℂ} (hc : ‖c‖ = 1) (x : Vec3) :
    projector (c • x) = projector x := by
  ext i j
  simp only [projector_apply, PiLp.smul_apply, smul_eq_mul, star_mul]
  have hcc : c * star c = (1 : ℂ) := by
    rw [complex_mul_star_self, hc]
    norm_num
  rw [show c * x i * (star (x j) * star c) = (c * star c) * (x i * star (x j)) by ring,
    hcc, one_mul]

theorem projector_neg (x : Vec3) : projector (-x) = projector x := by
  ext i j
  simp [projector_apply]

theorem continuous_projector : Continuous projector := by
  refine continuous_matrix fun i j => ?_
  exact (PiLp.continuous_apply 2 _ i).mul
    (continuous_star.comp (PiLp.continuous_apply 2 _ j))

theorem isCompact_projectorSet : IsCompact projectorSet := by
  have hs : {x : Vec3 | ‖x‖ = 1} = Metric.sphere (0 : Vec3) 1 := by
    ext x
    simp
  rw [projectorSet, hs]
  exact (isCompact_sphere (0 : Vec3) 1).image continuous_projector

theorem projector_isHermitian (x : Vec3) : (projector x).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, projector_apply, mul_comm]

theorem norm_sq_vec3 (x : Vec3) : ‖x‖ ^ 2 = ∑ i : Fin 3, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq x

theorem norm_sq_vec3_complex (x : Vec3) :
    ((‖x‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin 3, x i * star (x i) := by
  rw [norm_sq_vec3]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using (complex_mul_star_self (x i)).symm

theorem projector_trace (x : Vec3) : (projector x).trace = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [norm_sq_vec3_complex]
  simp [Matrix.trace, projector_apply]

theorem projectorSet_subset_traceOneHermitian : projectorSet ⊆ traceOneHermitian := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨projector_isHermitian x, ?_⟩
  rw [projector_trace x, hx]
  norm_num

/-- Frobenius norm squared of `A ∈ M₃(ℂ)`. -/
theorem frobenius_norm_sq (A : Mat3) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ 2 := by
  have hdef := Matrix.frobenius_norm_def A
  have hs_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [hdef, ← Real.rpow_natCast, ← Real.rpow_mul hs_nonneg]
  norm_num

theorem inner_vec3_eq (x y : Vec3) :
    @inner ℂ Vec3 _ x y = ∑ i : Fin 3, star (x i) * y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem projector_dist_sq {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (projector x) (projector y) ^ 2 = 2 - 2 * ‖@inner ℂ Vec3 _ x y‖ ^ 2 := by
  rw [dist_eq_norm, frobenius_norm_sq]
  have hcomp :
      ∑ i : Fin 3, ∑ j : Fin 3, ((‖(projector x - projector y) i j‖ ^ 2 : ℝ) : ℂ) =
        ((2 - 2 * ‖@inner ℂ Vec3 _ x y‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ i j : Fin 3,
        ((‖(projector x - projector y) i j‖ ^ 2 : ℝ) : ℂ) =
          (x i * star (x i)) * (x j * star (x j)) +
          (y i * star (y i)) * (y j * star (y j)) -
          (x i * star (y i)) * (star (x j) * y j) -
          (star (x i) * y i) * (x j * star (y j)) := by
      intro i j
      rw [← complex_mul_star_self]
      simp only [Matrix.sub_apply, projector_apply, star_sub, star_mul', star_star]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    have hx' : ∑ i : Fin 3, x i * star (x i) = 1 := by
      rw [← norm_sq_vec3_complex, hx]
      norm_num
    have hy' : ∑ i : Fin 3, y i * star (y i) = 1 := by
      rw [← norm_sq_vec3_complex, hy]
      norm_num
    have hxy1 : ∑ i : Fin 3, star (x i) * y i = @inner ℂ Vec3 _ x y := (inner_vec3_eq x y).symm
    have hxy2 : ∑ i : Fin 3, x i * star (y i) = star (@inner ℂ Vec3 _ x y) := by
      rw [inner_vec3_eq, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_comm]
    have hnorm : ((‖@inner ℂ Vec3 _ x y‖ ^ 2 : ℝ) : ℂ) =
        @inner ℂ Vec3 _ x y * star (@inner ℂ Vec3 _ x y) :=
      (complex_mul_star_self (@inner ℂ Vec3 _ x y)).symm
    rw [hx', hy', hxy1, hxy2]
    push_cast
    rw [← Complex.ofReal_pow, hnorm]
    ring
  exact Complex.ofReal_injective (by simpa using hcomp)

theorem projector_dist_le {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (projector x) (projector y) ≤ Real.sqrt 2 := by
  have hd := projector_dist_sq hx hy
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  nlinarith [sq_nonneg ‖@inner ℂ Vec3 _ x y‖, dist_nonneg (x := projector x) (y := projector y)]

theorem projector_dist_eq_sqrt_two_iff {x y : Vec3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    dist (projector x) (projector y) = Real.sqrt 2 ↔ @inner ℂ Vec3 _ x y = 0 := by
  have hd := projector_dist_sq hx hy
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  constructor
  · intro h
    rw [h] at hd
    have hns : ‖@inner ℂ Vec3 _ x y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖@inner ℂ Vec3 _ x y‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns)
  · intro h
    rw [h, norm_zero] at hd
    have hn := dist_nonneg (x := projector x) (y := projector y)
    have hp := Real.sqrt_nonneg (2 : ℝ)
    nlinarith

theorem diam_projectorSet : Metric.diam projectorSet = Real.sqrt 2 := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg 2)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact projector_dist_le hx hy
  · let u : Vec3 := EuclideanSpace.single 0 1
    let v : Vec3 := EuclideanSpace.single 1 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hv : ‖v‖ = 1 := by simp [v]
    have huv : @inner ℂ Vec3 _ u v = 0 := by simp [u, v, EuclideanSpace.inner_single_left]
    have hd := (projector_dist_eq_sqrt_two_iff hu hv).mpr huv
    rw [← hd]
    exact Metric.dist_le_diam_of_mem isCompact_projectorSet.isBounded
      ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩

/-! ## Borsuk Covering Definitions & Ambient Equivalence -/

/-- Covering of `X` by `m` subsets of `X` whose diameters are strictly smaller than `diam X`. -/
def HasSmallCover {α : Type*} [PseudoMetricSpace α] (X : Set α) (m : ℕ) : Prop :=
  ∃ C : Fin m → Set α,
    (∀ i, C i ⊆ X) ∧
    X ⊆ ⋃ i, C i ∧
    ∀ i, Metric.diam (C i) < Metric.diam X

/-- Covering of `X` by `m` bounded ambient sets of diameter strictly smaller than `diam X`. -/
def HasAmbientSmallCover {α : Type*} [PseudoMetricSpace α] (X : Set α) (m : ℕ) : Prop :=
  ∃ C : Fin m → Set α,
    (∀ i, Bornology.IsBounded (C i)) ∧
    X ⊆ ⋃ i, C i ∧
    ∀ i, Metric.diam (C i) < Metric.diam X

theorem hasSmallCover_iff_hasAmbientSmallCover {α : Type*} [PseudoMetricSpace α]
    {X : Set α} (hX : Bornology.IsBounded X) (m : ℕ) :
    HasSmallCover X m ↔ HasAmbientSmallCover X m := by
  constructor
  · rintro ⟨C, hCX, hcov, hdiam⟩
    exact ⟨C, fun i => hX.subset (hCX i), hcov, hdiam⟩
  · rintro ⟨C, hCb, hcov, hdiam⟩
    refine ⟨fun i => C i ∩ X, fun _ => Set.inter_subset_right, ?_, ?_⟩
    · intro x hx
      rcases Set.mem_iUnion.mp (hcov hx) with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi, hx⟩
    · intro i
      exact (Metric.diam_mono Set.inter_subset_left (hCb i)).trans_lt (hdiam i)

/-- The Borsuk number `b(X)` as the minimum `m` admitting an `m`-piece smaller-diameter cover. -/
noncomputable def borsukNumber {α : Type*} [PseudoMetricSpace α] (X : Set α) : ℕ :=
  sInf {m : ℕ | HasSmallCover X m}

theorem borsukNumber_eq_of_cover_and_obstruction {α : Type*} [PseudoMetricSpace α]
    {X : Set α} {n : ℕ} (hcov : HasSmallCover X n) (hobs : ∀ m < n, ¬ HasSmallCover X m) :
    borsukNumber X = n := by
  apply le_antisymm
  · exact Nat.sInf_le hcov
  · exact le_csInf ⟨n, hcov⟩ fun m hm => by
      by_contra hlt
      exact hobs m (Nat.lt_of_not_ge hlt) hm

theorem compact_diam_lt {α : Type*} [PseudoMetricSpace α] {C : Set α} (hC : IsCompact C)
    {d : ℝ} (hd : 0 < d) (hpair : ∀ x ∈ C, ∀ y ∈ C, dist x y < d) :
    Metric.diam C < d := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simpa using hd
  · obtain ⟨⟨x, y⟩, hxy, hmax⟩ := (hC.prod hC).exists_isMaxOn (hne.prod hne)
      (continuous_fst.dist continuous_snd).continuousOn
    have hbound : Metric.diam C ≤ dist x y := by
      apply Metric.diam_le_of_forall_dist_le dist_nonneg
      intro a ha b hb
      exact (isMaxOn_iff.mp hmax) (a, b) ⟨ha, hb⟩
    exact hbound.trans_lt (hpair x hxy.1 y hxy.2)

/-! ## Isometric Embedding into `ℝ⁸` -/

/-- Explicit orthonormal coordinates on the 8-dimensional real affine space of
trace-one `3 × 3` complex Hermitian matrices. -/
noncomputable def traceOneHermCoords8 (A : Mat3) : Vec8 :=
  WithLp.toLp 2 fun i : Fin 8 =>
    match i with
    | 0 => ((A 0 0).re - (A 1 1).re) / Real.sqrt 2
    | 1 => ((A 0 0).re + (A 1 1).re - 2 * (A 2 2).re) / Real.sqrt 6
    | 2 => Real.sqrt 2 * (A 0 1).re
    | 3 => Real.sqrt 2 * (A 0 1).im
    | 4 => Real.sqrt 2 * (A 0 2).re
    | 5 => Real.sqrt 2 * (A 0 2).im
    | 6 => Real.sqrt 2 * (A 1 2).re
    | 7 => Real.sqrt 2 * (A 1 2).im

/-- The embedded image of `projectorSet` in `ℝ⁸`. -/
def projectorSetR8 : Set Vec8 :=
  traceOneHermCoords8 '' projectorSet

theorem continuous_traceOneHermCoords8 : Continuous traceOneHermCoords8 := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem isCompact_projectorSetR8 : IsCompact projectorSetR8 :=
  isCompact_projectorSet.image continuous_traceOneHermCoords8

theorem traceOneHermCoords8_sub (A B : Mat3) :
    traceOneHermCoords8 (A - B) = traceOneHermCoords8 A - traceOneHermCoords8 B := by
  ext i
  fin_cases i <;> simp [traceOneHermCoords8] <;> ring

theorem traceOneHermCoords8_norm_sq (A : Mat3)
    (hA : A.IsHermitian) (htr : A.trace = 1 - 1) :
    ‖traceOneHermCoords8 A‖ ^ 2 = ‖A‖ ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have htr0 : A.trace = 0 := by simpa using htr
  have hdiag_im : ∀ i : Fin 3, (A i i).im = 0 := fun i => by
    have h := congrArg Complex.im (hA.apply i i)
    simp at h
    linarith
  have hdiag_re : (A 2 2).re = -((A 0 0).re + (A 1 1).re) := by
    change (∑ i : Fin 3, A i i) = 0 at htr0
    rw [Fin.sum_univ_three] at htr0
    have h := congrArg Complex.re htr0
    simp only [Complex.add_re, Complex.zero_re] at h
    linarith
  have hentry : ∀ i j : Fin 3, (A j i).re = (A i j).re ∧ (A j i).im = -(A i j).im :=
    fun i j => by
      have h := hA.apply i j
      exact ⟨by simpa using (congrArg Complex.re h),
             by have him := congrArg Complex.im h; simp at him; linarith⟩
  have hnorm_entry : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [EuclideanSpace.real_norm_sq_eq, frobenius_norm_sq]
  simp_rw [hnorm_entry, Fin.sum_univ_eight, Fin.sum_univ_three]
  dsimp [traceOneHermCoords8]
  rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, h2, h6,
    (hentry 0 1).1, (hentry 0 1).2,
    (hentry 0 2).1, (hentry 0 2).2,
    (hentry 1 2).1, (hentry 1 2).2,
    hdiag_im 0, hdiag_im 1, hdiag_im 2, hdiag_re]
  ring

theorem traceOneHermCoords8_dist {A B : Mat3}
    (hA : A ∈ traceOneHermitian) (hB : B ∈ traceOneHermitian) :
    dist (traceOneHermCoords8 A) (traceOneHermCoords8 B) = dist A B := by
  have hs : (A - B).IsHermitian := hA.1.sub hB.1
  have ht : (A - B).trace = 1 - 1 := by
    rw [Matrix.trace_sub, hA.2, hB.2]
  have hn := traceOneHermCoords8_norm_sq (A - B) hs ht
  rw [traceOneHermCoords8_sub] at hn
  rw [dist_eq_norm, dist_eq_norm]
  nlinarith [norm_nonneg (traceOneHermCoords8 A - traceOneHermCoords8 B), norm_nonneg (A - B)]

theorem traceOneHermCoords8_diam {S : Set Mat3} (hS : S ⊆ traceOneHermitian) :
    Metric.diam (traceOneHermCoords8 '' S) = Metric.diam S := by
  let f : S → Vec8 := fun A => traceOneHermCoords8 A.val
  have hf : Isometry f := Isometry.of_dist_eq fun A B =>
    traceOneHermCoords8_dist (hS A.property) (hS B.property)
  have hr : Set.range f = traceOneHermCoords8 '' S := by
    ext x
    constructor
    · rintro ⟨A, rfl⟩
      exact ⟨A.val, A.property, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨⟨A, hA⟩, rfl⟩
  have hi : Isometry (fun A : S => (A : Mat3)) := isometry_subtype_coe
  have hs : Set.range (fun A : S => (A : Mat3)) = S := by
    ext x
    constructor
    · rintro ⟨A, rfl⟩
      exact A.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  calc
    Metric.diam (traceOneHermCoords8 '' S) = Metric.diam (Set.range f) := by rw [hr]
    _ = Metric.diam (Set.univ : Set S) := hf.diam_range
    _ = Metric.diam (Set.range (fun A : S => (A : Mat3))) := hi.diam_range.symm
    _ = Metric.diam S := by rw [hs]

theorem diam_projectorSetR8 : Metric.diam projectorSetR8 = Real.sqrt 2 := by
  rw [projectorSetR8, traceOneHermCoords8_diam projectorSet_subset_traceOneHermitian,
    diam_projectorSet]

theorem hasSmallCover_projectorSetR8_iff (m : ℕ) :
    HasSmallCover projectorSetR8 m ↔ HasSmallCover projectorSet m := by
  constructor
  · rintro ⟨C, hC, hcov, hdiam⟩
    let D : Fin m → Set Mat3 := fun i => {A ∈ projectorSet | traceOneHermCoords8 A ∈ C i}
    have him : ∀ i, traceOneHermCoords8 '' D i = C i := fun i => by
      ext x
      constructor
      · rintro ⟨A, hA, rfl⟩
        exact hA.2
      · intro hx
        obtain ⟨A, hA, rfl⟩ := hC i hx
        exact ⟨A, ⟨hA, hx⟩, rfl⟩
    refine ⟨D, fun _ _ h => h.1, ?_, ?_⟩
    · intro A hA
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ⟨A, hA, rfl⟩)
      exact Set.mem_iUnion.mpr ⟨i, hA, hi⟩
    · intro i
      have hD : D i ⊆ traceOneHermitian :=
        fun _ h => projectorSet_subset_traceOneHermitian h.1
      rw [← traceOneHermCoords8_diam hD, him i, diam_projectorSet]
      rw [← diam_projectorSetR8]
      exact hdiam i
  · rintro ⟨C, hC, hcov, hdiam⟩
    refine ⟨fun i => traceOneHermCoords8 '' C i, ?_, ?_, ?_⟩
    · intro i x hx
      rcases hx with ⟨A, hA, rfl⟩
      exact ⟨A, hC i hA, rfl⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hA)
      exact Set.mem_iUnion.mpr ⟨i, A, hi, rfl⟩
    · intro i
      rw [traceOneHermCoords8_diam (fun _ h => projectorSet_subset_traceOneHermitian (hC i h)),
        diam_projectorSetR8]
      simpa [diam_projectorSet] using hdiam i

theorem borsukNumber_projectorSetR8_eq :
    borsukNumber projectorSetR8 = borsukNumber projectorSet := by
  simp only [borsukNumber, hasSmallCover_projectorSetR8_iff]

end BorsukCP2
