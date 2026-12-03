import BorsukCP2Model
import BorsukCP2UpperBound

/-!
# Failure of the `acprk` Hesse SIC Voronoi Partition

This module formalizes the section "原数值分区为何会漏掉直径" of
`borsuk-complex-projectors.md`:
- The 9 standard Hesse SIC centers `acprkCenter j r` obtained by cyclic shifts
  and `ω^r` phases of `(0, 1, -1) / √2`.
- For every `t ∈ (0, 1)`, the normalized vectors `u(t) = (0, 1, -t) / √(1 + t²)`
  and `v(t) = (0, t, -1) / √(1 + t²)` both lie strictly in the Voronoi cell of
  `acprkCenter 0 0 = (0, 1, -1) / √2`, while
  `‖P_{u(t)} - P_{v(t)}‖_F² = 2 - 8 t² / (1 + t²)² → 2`.
- Consequently, both the strict and closed Voronoi cells of `(0, 1, -1) / √2`
  have diameter `√2 = diam(X)`.
-/

open scoped Matrix Matrix.Norms.Frobenius BorsukCP2

namespace BorsukCP2

/-- The 9 Hesse SIC centers `acprkCenter j r` with `acprkCenter 0 0 = (0, 1, -1) / √2`. -/
noncomputable def acprkCenter (j r : Fin 3) : Vec3 :=
  WithLp.toLp 2 fun k =>
    if k = j + 1 then (Real.sqrt (1 / 2) : ℂ)
    else if k = j + 2 then -(omega3 ^ (r : ℕ)) * (Real.sqrt (1 / 2) : ℂ)
    else 0

theorem norm_acprkCenter (j r : Fin 3) : ‖acprkCenter j r‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3, sum_fin3_rot _ j]
  simp only [acprkCenter, PiLp.toLp_apply, (fin3_ne_succ j), (fin3_ne_add_two j),
    (fin3_succ_ne_add_two j).symm, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, norm_mul, norm_neg, norm_omega3_pow, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), zero_add]
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- The strict Voronoi cell of `acprkCenter 0 0 = (0, 1, -1) / √2`. -/
def acprkStrictVoronoiCell0 : Set Mat3 :=
  {P ∈ projectorSet | ∀ j r : Fin 3, (j, r) ≠ (0, 0) →
    projOverlap (acprkCenter j r) P < projOverlap (acprkCenter 0 0) P}

/-- The closed Voronoi cell of `acprkCenter 0 0 = (0, 1, -1) / √2`. -/
def acprkClosedVoronoiCell0 : Set Mat3 :=
  {P ∈ projectorSet | ∀ j r : Fin 3,
    projOverlap (acprkCenter j r) P ≤ projOverlap (acprkCenter 0 0) P}

theorem acprkStrict_subset_closed : acprkStrictVoronoiCell0 ⊆ acprkClosedVoronoiCell0 := by
  intro P hP
  refine ⟨hP.1, fun j r => ?_⟩
  by_cases h00 : (j, r) = (0, 0)
  · cases h00; exact le_rfl
  · exact (hP.2 j r h00).le

noncomputable def acprkVecU (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun i => match i with
    | 0 => 0
    | 1 => ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)
    | 2 => ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)

noncomputable def acprkVecV (t : ℝ) : Vec3 :=
  WithLp.toLp 2 fun i => match i with
    | 0 => 0
    | 1 => ((t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)
    | 2 => ((-1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)

theorem norm_acprkVecU (t : ℝ) : ‖acprkVecU t‖ = 1 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3, Fin.sum_univ_three]
  simp only [acprkVecU, PiLp.toLp_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  change ‖((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)‖ ^ 2 +
      ‖((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, div_pow, div_pow, one_pow, neg_sq, Real.sq_sqrt hp.le]
  field_simp

theorem norm_acprkVecV (t : ℝ) : ‖acprkVecV t‖ = 1 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3, Fin.sum_univ_three]
  simp only [acprkVecV, PiLp.toLp_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  change ‖((t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)‖ ^ 2 +
      ‖((-1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, div_pow, div_pow, neg_sq, one_pow, Real.sq_sqrt hp.le]
  field_simp; ring

theorem acprk_overlap_formula (j r : Fin 3) (a b : ℝ) :
    let x : Vec3 := WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => (a : ℂ) | 2 => (-b : ℂ)
    projOverlap (acprkCenter j r) (projector x) =
      if j = 0 then
        if r = 0 then (a + b) ^ 2 / 2 else (a ^ 2 - a * b + b ^ 2) / 2
      else if j = 1 then b ^ 2 / 2
      else a ^ 2 / 2 := by
  intro x
  rw [projOverlap_projector]
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hs2 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j
  · fin_cases r
    · change ‖⟪acprkCenter 0 0, x⟫‖ ^ 2 = (a + b) ^ 2 / 2
      have hin : ⟪acprkCenter 0 0, x⟫ = ((Real.sqrt (1 / 2) * (a + b) : ℝ) : ℂ) := by
        rw [inner_vec3_eq, Fin.sum_univ_three]
        simp [acprkCenter, x]
        ring
      rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hs2]
      norm_num; ring
    · change ‖⟪acprkCenter 0 1, x⟫‖ ^ 2 = (a ^ 2 - a * b + b ^ 2) / 2
      have hin : ⟪acprkCenter 0 1, x⟫ =
          ((Real.sqrt (1 / 2) : ℂ) * ((a : ℂ) + star omega3 * (b : ℂ))) := by
        rw [inner_vec3_eq, Fin.sum_univ_three]
        simp [acprkCenter, x]
        ring
      rw [hin, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, hs2, hre, omega3_eq]
      have hcr : (star ({ re := -1 / 2, im := Real.sqrt 3 / 2 } : ℂ)).re = -1 / 2 :=
        Complex.conj_re _
      have hci : (star ({ re := -1 / 2, im := Real.sqrt 3 / 2 } : ℂ)).im = -(Real.sqrt 3 / 2) :=
        Complex.conj_im _
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      rw [hcr, hci]
      nlinarith
    · change ‖⟪acprkCenter 0 2, x⟫‖ ^ 2 = (a ^ 2 - a * b + b ^ 2) / 2
      have hin : ⟪acprkCenter 0 2, x⟫ =
          ((Real.sqrt (1 / 2) : ℂ) * ((a : ℂ) + star (omega3 ^ 2) * (b : ℂ))) := by
        rw [inner_vec3_eq, Fin.sum_univ_three]
        simp [acprkCenter, x]
        ring
      rw [hin, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, hs2, hre, omega3_sq_eq]
      have hcr : (star ({ re := -1 / 2, im := -(Real.sqrt 3 / 2) } : ℂ)).re = -1 / 2 :=
        Complex.conj_re _
      have hci : (star ({ re := -1 / 2, im := -(Real.sqrt 3 / 2) } : ℂ)).im = -(-(Real.sqrt 3 / 2)) :=
        Complex.conj_im _
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      rw [hcr, hci]
      nlinarith
  · change ‖⟪acprkCenter 1 r, x⟫‖ ^ 2 = b ^ 2 / 2
    have hin : ⟪acprkCenter 1 r, x⟫ = ((Real.sqrt (1 / 2) * (-b) : ℝ) : ℂ) := by
      rw [inner_vec3_eq, Fin.sum_univ_three]
      simp [acprkCenter, x]
    rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, hs2]
    norm_num; ring
  · change ‖⟪acprkCenter 2 r, x⟫‖ ^ 2 = a ^ 2 / 2
    have hin : ⟪acprkCenter 2 r, x⟫ =
        (-(star (omega3 ^ (r : ℕ))) * (Real.sqrt (1 / 2) : ℂ) * (a : ℂ)) := by
      rw [inner_vec3_eq, Fin.sum_univ_three]
      simp [acprkCenter, x]
    rw [hin, norm_mul, norm_mul, norm_neg, norm_star, norm_omega3_pow, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_eq_abs, mul_pow, sq_abs, hs2]
    norm_num; ring

theorem acprk_u_and_v_mem_strictVoronoi {t : ℝ} (ht0 : 0 < t) (_ht1 : t < 1) :
    projector (acprkVecU t) ∈ acprkStrictVoronoiCell0 ∧
    projector (acprkVecV t) ∈ acprkStrictVoronoiCell0 := by
  let s : ℝ := Real.sqrt (1 + t ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hmem : ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ x : Vec3,
        x = (WithLp.toLp 2 fun i => match i with | 0 => 0 | 1 => (a : ℂ) | 2 => (-b : ℂ)) →
        ‖x‖ = 1 →
        projector x ∈ acprkStrictVoronoiCell0 := by
    intro a b ha hb x hx_eq hx_norm
    refine ⟨⟨x, hx_norm, rfl⟩, fun j r hjr => ?_⟩
    rw [hx_eq, acprk_overlap_formula j r a b, acprk_overlap_formula 0 0 a b]
    have h00_val : (if (0 : Fin 3) = 0 then
        if (0 : Fin 3) = 0 then (a + b) ^ 2 / 2 else (a ^ 2 - a * b + b ^ 2) / 2
      else if (0 : Fin 3) = 1 then b ^ 2 / 2 else a ^ 2 / 2) = (a + b) ^ 2 / 2 := rfl
    rw [h00_val]
    fin_cases j <;> fin_cases r
    · exact absurd rfl hjr
    · dsimp; nlinarith [mul_pos ha hb]
    · dsimp; nlinarith [mul_pos ha hb]
    · dsimp; nlinarith [mul_pos ha hb, sq_nonneg a]
    · dsimp; nlinarith [mul_pos ha hb, sq_nonneg a]
    · dsimp; nlinarith [mul_pos ha hb, sq_nonneg a]
    · dsimp; nlinarith [mul_pos ha hb, sq_nonneg b]
    · dsimp; nlinarith [mul_pos ha hb, sq_nonneg b]
    · dsimp; nlinarith [mul_pos ha hb, sq_nonneg b]
  refine ⟨?_, ?_⟩
  · refine hmem (1 / s) (t / s) (div_pos one_pos hs_pos) (div_pos ht0 hs_pos)
      (acprkVecU t) ?_ (norm_acprkVecU t)
    ext i
    fin_cases i <;> simp [acprkVecU, s, neg_div]
  · refine hmem (t / s) (1 / s) (div_pos ht0 hs_pos) (div_pos one_pos hs_pos)
      (acprkVecV t) ?_ (norm_acprkVecV t)
    ext i
    fin_cases i <;> simp [acprkVecV, s, neg_div]

theorem acprk_u_v_dist_sq (t : ℝ) :
    dist (projector (acprkVecU t)) (projector (acprkVecV t)) ^ 2 =
      2 - 8 * t ^ 2 / (1 + t ^ 2) ^ 2 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hp.le
  rw [projector_dist_sq (norm_acprkVecU t) (norm_acprkVecV t)]
  have hin : ⟪acprkVecU t, acprkVecV t⟫ = ((2 * t / (1 + t ^ 2) : ℝ) : ℂ) := by
    rw [inner_vec3_eq, Fin.sum_univ_three]
    simp only [acprkVecU, acprkVecV, PiLp.toLp_apply, star_zero, zero_mul, zero_add]
    have hinv : (Real.sqrt (1 + t ^ 2) : ℂ) * (Real.sqrt (1 + t ^ 2) : ℂ) = ((1 + t ^ 2 : ℝ) : ℂ) := by
      rw [← sq]
      exact_mod_cast hs
    have hs_ne : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp)
    have hconj1 : star ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) = ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hconj2 : star ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) = ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    change star ((1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * ((t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) +
        star ((-t / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * ((-1 / Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) =
      ((2 * t / (1 + t ^ 2) : ℝ) : ℂ)
    rw [hconj1, hconj2]
    push_cast
    have hden : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp [hs_ne, hden]
    rw [show (Real.sqrt (1 + t ^ 2) : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by exact_mod_cast hs]
    push_cast
    field_simp [hden]
    ring
  rw [hin, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

/-- The strict Voronoi cell of `(0, 1, -1) / √2` has full diameter `√2`. -/
theorem diam_acprkStrictVoronoiCell0 :
    Metric.diam acprkStrictVoronoiCell0 = Real.sqrt 2 := by
  apply le_antisymm
  · exact (Metric.diam_mono (fun _ h => h.1) isCompact_projectorSet.isBounded).trans
      diam_projectorSet.le
  · apply le_of_forall_pos_lt_add
    intro ε hε
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    let δ : ℝ := min (Real.sqrt 2 / 2) ε
    have hδ : 0 < δ := lt_min (by positivity) hε
    have hd_sq : (Real.sqrt 2 - δ) ^ 2 < 2 := by
      have h1 : δ ≤ Real.sqrt 2 / 2 := min_le_left _ _
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    let t : ℝ := min (1 / 2 : ℝ) (Real.sqrt ((2 - (Real.sqrt 2 - δ) ^ 2) / 16))
    have ht0 : 0 < t := lt_min (by norm_num) (Real.sqrt_pos.mpr (by linarith))
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have h8t : 8 * t ^ 2 / (1 + t ^ 2) ^ 2 < 2 - (Real.sqrt 2 - δ) ^ 2 := by
      have ht_le : t ^ 2 ≤ (2 - (Real.sqrt 2 - δ) ^ 2) / 16 := by
        have hle : t ≤ Real.sqrt ((2 - (Real.sqrt 2 - δ) ^ 2) / 16) := min_le_right _ _
        have hs := pow_le_pow_left₀ ht0.le hle 2
        rwa [Real.sq_sqrt (by linarith)] at hs
      have hden : 1 < (1 + t ^ 2) ^ 2 := by nlinarith [sq_pos_of_pos ht0]
      have h1 : 8 * t ^ 2 / (1 + t ^ 2) ^ 2 < 8 * t ^ 2 := by
        exact div_lt_self (by positivity) hden
      linarith
    have ⟨hu, hv⟩ := acprk_u_and_v_mem_strictVoronoi ht0 ht1
    have hdist_gt : (Real.sqrt 2 - δ) ^ 2 <
        dist (projector (acprkVecU t)) (projector (acprkVecV t)) ^ 2 := by
      rw [acprk_u_v_dist_sq]
      linarith
    have hdist_gt' : Real.sqrt 2 - δ <
        dist (projector (acprkVecU t)) (projector (acprkVecV t)) := by
      by_contra hle
      have hle' := not_lt.mp hle
      have hsq := pow_le_pow_left₀ dist_nonneg hle' 2
      linarith
    have hle_diam : dist (projector (acprkVecU t)) (projector (acprkVecV t)) ≤
        Metric.diam acprkStrictVoronoiCell0 :=
      Metric.dist_le_diam_of_mem
        (isCompact_projectorSet.isBounded.subset fun _ h => h.1) hu hv
    have hδ_le : δ ≤ ε := min_le_right _ _
    linarith

/-- The closed Voronoi cell of `(0, 1, -1) / √2` also has full diameter `√2`. -/
theorem diam_acprkClosedVoronoiCell0 :
    Metric.diam acprkClosedVoronoiCell0 = Real.sqrt 2 := by
  apply le_antisymm
  · exact (Metric.diam_mono (fun _ h => h.1) isCompact_projectorSet.isBounded).trans
      diam_projectorSet.le
  · rw [← diam_acprkStrictVoronoiCell0]
    exact Metric.diam_mono acprkStrict_subset_closed
      (isCompact_projectorSet.isBounded.subset fun _ h => h.1)

end BorsukCP2
