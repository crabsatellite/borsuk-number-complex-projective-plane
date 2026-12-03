import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Tactic.NormNum.RealSqrt
import BorsukCP2Model

/-!
# Explicit Nine-Cap Upper Bound for `projectorSet`

This module formalizes the exact 9-piece closed covering of `projectorSet`
from `borsuk-complex-projectors.md` (`ε = 1/5000`, `τ = 1/2 + ε/8`):
- `closedCap j r` for `j, r : Fin 3`,
- `exists_capScore_gt_tau`: every unit vector `x ∈ ℂ³` achieves score `> τ`
  on at least one perturbed center `capCenter ε j r`,
- `closedCap_diam_le`: every cap has diameter at most `√(2 - 2 / 20000²) < √2`,
- `hasSmallCover_nine`: `HasSmallCover projectorSet 9` (purely kernel-checked).
-/

open scoped Matrix Matrix.Norms.Frobenius BorsukCP2

namespace BorsukCP2

noncomputable def omega3 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

noncomputable def epsParam : ℝ := 1 / 5000
noncomputable def tauParam : ℝ := 1 / 2 + epsParam / 8
noncomputable def etaParam : ℝ := 9 * epsParam / 8

theorem omega3_eq : omega3 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [omega3, harg, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h1 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  apply Complex.ext <;> simp

theorem omega3_sq_eq : omega3 ^ 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [omega3_eq]
  apply Complex.ext
  · simp [pow_two, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [pow_two, Complex.mul_im]
    ring

theorem omega3_cubed : omega3 ^ 3 = 1 := by
  rw [pow_succ, omega3_sq_eq, omega3_eq]
  apply Complex.ext
  · simp [Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [Complex.mul_im]
    ring

theorem one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq_eq, omega3_eq]
  apply Complex.ext <;> (simp; try ring)

theorem norm_omega3 : ‖omega3‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    Complex.sq_norm, Complex.normSq_apply, omega3_eq]
  simp only
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

theorem norm_omega3_pow (r : ℕ) : ‖omega3 ^ r‖ = 1 := by
  rw [norm_pow, norm_omega3, one_pow]

theorem sum_star_omega3_pow : ∑ r : Fin 3, star (omega3 ^ (r : ℕ)) = 0 := by
  rw [Fin.sum_univ_three]
  have h := congrArg star one_add_omega3_add_sq
  simpa using h

theorem sum_star_omega3_pow_sq : ∑ r : Fin 3, star (omega3 ^ (r : ℕ)) ^ 2 = 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, star_one, one_pow, Fin.val_one, pow_one, Fin.val_two]
  have h1 : (omega3 ^ 2) ^ 2 = omega3 := by
    calc
      (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
      _ = omega3 := by rw [omega3_cubed, one_mul]
  rw [← star_pow, ← star_pow, h1, ← star_one, ← star_add, ← star_add]
  have h0 : 1 + omega3 ^ 2 + omega3 = 0 := by
    linear_combination one_add_omega3_add_sq
  rw [h0, star_zero]

/-- The 9 perturbed centers `c_{jr}(s) = √((1+s)/2) e_j + ω^r √((1-s)/2) e_{j+1}`. -/
noncomputable def capCenter (s : ℝ) (j r : Fin 3) : Vec3 :=
  WithLp.toLp 2 fun k =>
    if k = j then (Real.sqrt ((1 + s) / 2) : ℂ)
    else if k = j + 1 then omega3 ^ (r : ℕ) * (Real.sqrt ((1 - s) / 2) : ℂ)
    else 0

theorem fin3_ne_succ (j : Fin 3) : j ≠ j + 1 := by
  fin_cases j <;> decide

theorem fin3_succ_ne_add_two (j : Fin 3) : j + 1 ≠ j + 2 := by
  fin_cases j <;> decide

theorem fin3_ne_add_two (j : Fin 3) : j ≠ j + 2 := by
  fin_cases j <;> decide

theorem capCenter_apply_self (s : ℝ) (j r : Fin 3) :
    capCenter s j r j = (Real.sqrt ((1 + s) / 2) : ℂ) := by
  simp [capCenter]

theorem capCenter_apply_succ (s : ℝ) (j r : Fin 3) :
    capCenter s j r (j + 1) = omega3 ^ (r : ℕ) * (Real.sqrt ((1 - s) / 2) : ℂ) := by
  simp [capCenter, (fin3_ne_succ j).symm]

theorem capCenter_apply_add_two (s : ℝ) (j r : Fin 3) :
    capCenter s j r (j + 2) = 0 := by
  simp [capCenter, (fin3_ne_add_two j).symm, (fin3_succ_ne_add_two j).symm]

theorem sum_fin3_rot {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (j : Fin 3) :
    ∑ k : Fin 3, f k = f j + f (j + 1) + f (j + 2) := by
  fin_cases j <;> simp [Fin.sum_univ_three] <;> abel

theorem norm_capCenter {s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (j r : Fin 3) :
    ‖capCenter s j r‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_vec3, sum_fin3_rot _ j,
    capCenter_apply_self, capCenter_apply_succ, capCenter_apply_add_two]
  simp only [Complex.norm_real, norm_mul, norm_omega3_pow, one_mul, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs]
  rw [sq_abs, sq_abs, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  ring

/-- Overlap score `|⟨c_{jr}(s), x⟩|²`. -/
noncomputable def capScore (s : ℝ) (j r : Fin 3) (x : Vec3) : ℝ :=
  ‖⟪capCenter s j r, x⟫‖ ^ 2

/-- Well-defined overlap `Re ⟨c, P c⟩` for `P = P_x` (independent of representative `x`). -/
noncomputable def projOverlap (c : Vec3) (P : Mat3) : ℝ :=
  (⟪c, WithLp.toLp 2 (P *ᵥ c.ofLp)⟫).re

theorem projOverlap_projector (c x : Vec3) :
    projOverlap c (projector x) = ‖⟪c, x⟫‖ ^ 2 := by
  have hc : ⟪c, WithLp.toLp 2 (projector x *ᵥ c.ofLp)⟫ = ⟪c, x⟫ * star ⟪c, x⟫ := by
    simp only [inner_vec3_eq, Matrix.mulVec, dotProduct, projector_apply,
      Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_mul, star_star]
    ring
  rw [projOverlap, hc, complex_mul_star_self]
  exact Complex.ofReal_re _

theorem continuous_projOverlap (c : Vec3) : Continuous (projOverlap c) := by
  unfold projOverlap
  refine Complex.continuous_re.comp ?_
  refine Continuous.inner continuous_const ?_
  refine (PiLp.continuous_toLp 2 _).comp ?_
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ => ?_
  have hij : Continuous fun A : Mat3 => A i j := by
    change Continuous fun A : Fin 3 → Fin 3 → ℂ => A i j
    exact (continuous_apply j).comp (continuous_apply i)
  exact hij.mul continuous_const

/-- The nine explicit closed caps `C_{jr} = {P_x ∈ X : |⟨c_{jr}(ε), x⟩|² ≥ τ}`. -/
def closedCap (j r : Fin 3) : Set Mat3 :=
  {P ∈ projectorSet | tauParam ≤ projOverlap (capCenter epsParam j r) P}

theorem mem_closedCap_projector_iff (j r : Fin 3) {x : Vec3} (hx : ‖x‖ = 1) :
    projector x ∈ closedCap j r ↔ tauParam ≤ capScore epsParam j r x := by
  simp only [closedCap, Set.mem_sep_iff, projOverlap_projector, capScore]
  exact ⟨fun h => h.2, fun h => ⟨⟨x, hx, rfl⟩, h⟩⟩

theorem isClosed_closedCap (j r : Fin 3) : IsClosed (closedCap j r) :=
  isCompact_projectorSet.isClosed.inter
    (isClosed_le continuous_const (continuous_projOverlap (capCenter epsParam j r)))

theorem isCompact_closedCap (j r : Fin 3) : IsCompact (closedCap j r) :=
  isCompact_projectorSet.of_isClosed_subset (isClosed_closedCap j r) fun _ h => h.1

theorem inner_capCenter (s : ℝ) (j r : Fin 3) (x : Vec3) :
    ⟪capCenter s j r, x⟫ =
      (Real.sqrt ((1 + s) / 2) : ℂ) * x j +
      star (omega3 ^ (r : ℕ)) * (Real.sqrt ((1 - s) / 2) : ℂ) * x (j + 1) := by
  rw [inner_vec3_eq, sum_fin3_rot _ j, capCenter_apply_self, capCenter_apply_succ,
    capCenter_apply_add_two]
  have hre_star : ∀ a : ℝ, star (a : ℂ) = (a : ℂ) := fun a => Complex.conj_ofReal a
  simp only [star_mul, hre_star, star_zero, zero_mul, add_zero]
  ring

/-! ## Baseline Sums at `s = 0` -/

theorem norm_sq_eq_re_star_mul_self (z : ℂ) : ‖z‖ ^ 2 = (star z * z).re := by
  rw [complex_star_mul_self]
  exact (Complex.ofReal_re _).symm

theorem capScore_zero_eq (j r : Fin 3) (x : Vec3) :
    capScore 0 j r x =
      (‖x j‖ ^ 2 + ‖x (j + 1)‖ ^ 2) / 2 +
      (star (omega3 ^ (r : ℕ)) * (star (x j) * x (j + 1))).re := by
  have hinner : ⟪capCenter 0 j r, x⟫ =
      (Real.sqrt (1 / 2) : ℂ) * (x j + star (omega3 ^ (r : ℕ)) * x (j + 1)) := by
    rw [inner_capCenter]
    norm_num
    ring
  rw [capScore, hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    sq_abs, Real.sq_sqrt (by norm_num), norm_sq_eq_re_star_mul_self]
  have hprod :
      star (x j + star (omega3 ^ (r : ℕ)) * x (j + 1)) *
        (x j + star (omega3 ^ (r : ℕ)) * x (j + 1)) =
        star (x j) * x j +
        (omega3 ^ (r : ℕ) * star (omega3 ^ (r : ℕ))) * (star (x (j + 1)) * x (j + 1)) +
        (star (omega3 ^ (r : ℕ)) * (star (x j) * x (j + 1)) +
          star (star (omega3 ^ (r : ℕ)) * (star (x j) * x (j + 1)))) := by
    simp only [star_add, star_mul, star_star]
    ring
  have ho : omega3 ^ (r : ℕ) * star (omega3 ^ (r : ℕ)) = 1 := by
    rw [complex_mul_star_self, norm_omega3_pow]
    norm_num
  have hxj : (star (x j) * x j).re = ‖x j‖ ^ 2 := (norm_sq_eq_re_star_mul_self _).symm
  have hxj1 : (star (x (j + 1)) * x (j + 1)).re = ‖x (j + 1)‖ ^ 2 :=
    (norm_sq_eq_re_star_mul_self _).symm
  have hcw : ∀ c : ℂ, (star c).re = c.re := Complex.conj_re
  rw [hprod, ho, one_mul, Complex.add_re, Complex.add_re, Complex.add_re, hxj, hxj1, hcw]
  ring

theorem sum_capScore_zero_pair (j : Fin 3) (x : Vec3) :
    ∑ r : Fin 3, capScore 0 j r x = 3 * (‖x j‖ ^ 2 + ‖x (j + 1)‖ ^ 2) / 2 := by
  simp_rw [capScore_zero_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hre : ∑ r : Fin 3, (star (omega3 ^ (r : ℕ)) * (star (x j) * x (j + 1))).re = 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, sum_star_omega3_pow, zero_mul, Complex.zero_re]
  rw [hre]
  ring

theorem sum_sq_capScore_zero_pair (j : Fin 3) (x : Vec3) :
    ∑ r : Fin 3, capScore 0 j r x ^ 2 =
      3 * (‖x j‖ ^ 2 + ‖x (j + 1)‖ ^ 2) ^ 2 / 4 + 3 * ‖x j‖ ^ 2 * ‖x (j + 1)‖ ^ 2 / 2 := by
  let a : ℝ := (‖x j‖ ^ 2 + ‖x (j + 1)‖ ^ 2) / 2
  let z : ℂ := star (x j) * x (j + 1)
  have hterm : ∀ r : Fin 3,
      capScore 0 j r x ^ 2 =
        a ^ 2 + 2 * a * (star (omega3 ^ (r : ℕ)) * z).re +
        (star (omega3 ^ (r : ℕ)) * z).re ^ 2 := fun r => by
    rw [capScore_zero_eq]
    dsimp [a, z]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have h1 : ∑ r : Fin 3, (star (omega3 ^ (r : ℕ)) * z).re = 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, sum_star_omega3_pow, zero_mul, Complex.zero_re]
  have h2 : ∑ r : Fin 3, (star (omega3 ^ (r : ℕ)) * z).re ^ 2 = 3 * ‖z‖ ^ 2 / 2 := by
    have hre_sq : ∀ w : ℂ, w.re ^ 2 = (w ^ 2 + star w ^ 2 + 2 * (w * star w)).re / 4 :=
      fun w => by
        have hcr : (star w).re = w.re := Complex.conj_re w
        have hci : (star w).im = -w.im := Complex.conj_im w
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat,
          Complex.im_ofNat, pow_two]
        rw [hcr, hci]
        ring
    have hz : ∀ r : Fin 3,
        (star (omega3 ^ (r : ℕ)) * z).re ^ 2 =
          ((star (omega3 ^ (r : ℕ)) ^ 2 * z ^ 2 +
            omega3 ^ (2 * (r : ℕ)) * star z ^ 2).re + 2 * ‖z‖ ^ 2) / 4 := fun r => by
      rw [hre_sq (star (omega3 ^ (r : ℕ)) * z)]
      have hm : (star (omega3 ^ (r : ℕ)) * z) * star (star (omega3 ^ (r : ℕ)) * z) =
          ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        have ho : star (omega3 ^ (r : ℕ)) * omega3 ^ (r : ℕ) = 1 := by
          rw [complex_star_mul_self, norm_omega3_pow]; norm_num
        calc
          (star (omega3 ^ (r : ℕ)) * z) * star (star (omega3 ^ (r : ℕ)) * z)
              = (star (omega3 ^ (r : ℕ)) * omega3 ^ (r : ℕ)) * (z * star z) := by
                simp only [star_mul, star_star]; ring
          _ = z * star z := by rw [ho, one_mul]
          _ = ((‖z‖ ^ 2 : ℝ) : ℂ) := complex_mul_star_self z
      have hsq : star (star (omega3 ^ (r : ℕ)) * z) ^ 2 =
          omega3 ^ (2 * (r : ℕ)) * star z ^ 2 := by
        simp only [star_mul, star_star]
        ring
      have hsq1 : (star (omega3 ^ (r : ℕ)) * z) ^ 2 = star (omega3 ^ (r : ℕ)) ^ 2 * z ^ 2 := by
        ring
      rw [hm, hsq, hsq1, Complex.add_re, Complex.add_re]
      have h2re : (2 * ((‖z‖ ^ 2 : ℝ) : ℂ)).re = 2 * ‖z‖ ^ 2 := by
        rw [show (2 : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) = ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) by norm_cast,
          Complex.ofReal_re]
      rw [h2re]
    simp_rw [hz, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Complex.re_sum]
    have hs1 : ∑ r : Fin 3, star (omega3 ^ (r : ℕ)) ^ 2 = 0 := sum_star_omega3_pow_sq
    have hs2 : ∑ r : Fin 3, omega3 ^ (2 * (r : ℕ)) = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, mul_zero, pow_zero, Fin.val_one, mul_one, Fin.val_two]
      have h4 : omega3 ^ 4 = omega3 := by
        calc
          omega3 ^ 4 = omega3 ^ 3 * omega3 := by ring
          _ = omega3 := by rw [omega3_cubed, one_mul]
      rw [show 2 * 2 = 4 from rfl, h4]
      linear_combination one_add_omega3_add_sq
    have hsum_re :
        (∑ r : Fin 3,
          (star (omega3 ^ (r : ℕ)) ^ 2 * z ^ 2 +
            omega3 ^ (2 * (r : ℕ)) * star z ^ 2)).re = 0 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs1, hs2]
      simp
    rw [hsum_re]
    ring
  have hzn : ‖z‖ ^ 2 = ‖x j‖ ^ 2 * ‖x (j + 1)‖ ^ 2 := by
    dsimp [z]
    rw [norm_mul, Complex.norm_conj, mul_pow]
  rw [h1, h2, hzn]
  dsimp [a]
  ring

theorem sum_baseline_scores {x : Vec3} (hx : ‖x‖ = 1) :
    ∑ j : Fin 3, ∑ r : Fin 3, capScore 0 j r x = 3 := by
  simp_rw [sum_capScore_zero_pair]
  have h1 : ∑ j : Fin 3, ‖x j‖ ^ 2 = 1 := by
    rw [← norm_sq_vec3, hx, one_pow]
  rw [Fin.sum_univ_three] at h1 ⊢
  simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  linarith

theorem sum_sq_baseline_scores {x : Vec3} (hx : ‖x‖ = 1) :
    ∑ j : Fin 3, ∑ r : Fin 3, capScore 0 j r x ^ 2 = 3 / 2 := by
  simp_rw [sum_sq_capScore_zero_pair]
  have h1 : ∑ j : Fin 3, ‖x j‖ ^ 2 = 1 := by
    rw [← norm_sq_vec3, hx, one_pow]
  rw [Fin.sum_univ_three] at h1 ⊢
  simp only [Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  nlinarith [sq_nonneg (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 - 1)]

/-! ## Orthogonal Frame Inequality for Perturbation & Diameter Bounds -/

theorem unit_pair_diff_and_sum_bound {u v x : Vec3}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hx : ‖x‖ = 1) :
    |‖⟪u, x⟫‖ ^ 2 - ‖⟪v, x⟫‖ ^ 2| ≤ Real.sqrt (1 - ‖⟪u, v⟫‖ ^ 2) ∧
    ‖⟪x, u⟫‖ ^ 2 + ‖⟪x, v⟫‖ ^ 2 ≤ 1 + ‖⟪u, v⟫‖ := by
  have hcsu : ‖⟪u, x⟫‖ ≤ 1 := by
    calc
      ‖⟪u, x⟫‖ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
      _ = 1 := by rw [hu, hx, mul_one]
  have hcsv : ‖⟪v, x⟫‖ ≤ 1 := by
    calc
      ‖⟪v, x⟫‖ ≤ ‖v‖ * ‖x‖ := norm_inner_le_norm v x
      _ = 1 := by rw [hv, hx, mul_one]
  have hxu_eq : ‖⟪x, u⟫‖ = ‖⟪u, x⟫‖ := by
    rw [← inner_conj_symm u x, RCLike.norm_conj]
  have hxv_eq : ‖⟪x, v⟫‖ = ‖⟪v, x⟫‖ := by
    rw [← inner_conj_symm v x, RCLike.norm_conj]
  by_cases huv0 : ⟪u, v⟫ = 0
  · rw [huv0, norm_zero, zero_pow (by decide), sub_zero, Real.sqrt_one, add_zero]
    have h1 : 0 ≤ ‖⟪u, x⟫‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖⟪v, x⟫‖ ^ 2 := sq_nonneg _
    have h3 : ‖⟪u, x⟫‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪u, x⟫]
    have h4 : ‖⟪v, x⟫‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ⟪v, x⟫]
    have horth : ‖⟪u, x⟫‖ ^ 2 + ‖⟪v, x⟫‖ ^ 2 ≤ 1 := by
      have hb :
          ‖x - ⟪u, x⟫ • u - ⟪v, x⟫ • v‖ ^ 2 =
            1 - ‖⟪u, x⟫‖ ^ 2 - ‖⟪v, x⟫‖ ^ 2 := by
        have hcomp :
            ⟪x - ⟪u, x⟫ • u - ⟪v, x⟫ • v,
             x - ⟪u, x⟫ • u - ⟪v, x⟫ • v⟫ =
              ((1 - ‖⟪u, x⟫‖ ^ 2 - ‖⟪v, x⟫‖ ^ 2 : ℝ) : ℂ) := by
          have hvu : ⟪v, u⟫ = 0 := by rw [← inner_conj_symm, huv0, map_zero]
          have hux : ⟪x, u⟫ = star ⟪u, x⟫ := by rw [Complex.star_def, inner_conj_symm]
          have hvx : ⟪x, v⟫ = star ⟪v, x⟫ := by rw [Complex.star_def, inner_conj_symm]
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            huv0, hvu, mul_zero, sub_zero]
          simp only [inner_self_eq_norm_sq_to_K, hu, hv, hx]
          rw [hux, hvx]
          have nu : ((‖⟪u, x⟫‖ ^ 2 : ℝ) : ℂ) = ⟪u, x⟫ * star ⟪u, x⟫ :=
            (complex_mul_star_self ⟪u, x⟫).symm
          have nv : ((‖⟪v, x⟫‖ ^ 2 : ℝ) : ℂ) = ⟪v, x⟫ * star ⟪v, x⟫ :=
            (complex_mul_star_self ⟪v, x⟫).symm
          push_cast
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, nu, nv]
          ring
        have hre := congrArg RCLike.re hcomp
        rw [inner_self_eq_norm_sq] at hre
        simpa [-Complex.ofReal_pow] using hre
      linarith [sq_nonneg ‖x - ⟪u, x⟫ • u - ⟪v, x⟫ • v‖]
    refine ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [hxu_eq, hxv_eq]
    exact horth
  · let r : ℝ := ‖⟪u, v⟫‖
    have hr_pos : 0 < r := norm_pos_iff.mpr huv0
    have hr_le : r ≤ 1 := by
      calc
        r ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
        _ = 1 := by rw [hu, hv, mul_one]
    let α : ℂ := star ⟪u, v⟫ / (r : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_self hr_pos.ne']
    let v' : Vec3 := α • v
    have hv' : ‖v'‖ = 1 := by rw [norm_smul, hα_norm, hv, mul_one]
    have huv' : ⟪u, v'⟫ = (r : ℂ) := by
      rw [inner_smul_right]
      dsimp [α]
      rw [div_mul_eq_mul_div]
      change (star ⟪u, v⟫ * ⟪u, v⟫) / (r : ℂ) = (r : ℂ)
      rw [complex_star_mul_self, Complex.ofReal_pow]
      dsimp [r]
      field_simp [hr_pos.ne']
    have hv'x : ‖⟪v', x⟫‖ = ‖⟪v, x⟫‖ := by
      rw [inner_smul_left, norm_mul, RCLike.norm_conj, hα_norm, one_mul]
    let a : Vec3 := u - v'
    let b : Vec3 := u + v'
    have hab : ⟪a, b⟫ = 0 := by
      have hv'u : ⟪v', u⟫ = (r : ℂ) := by
        rw [← inner_conj_symm, huv', Complex.conj_ofReal]
      simp only [a, b, inner_sub_left, inner_add_right]
      simp only [inner_self_eq_norm_sq_to_K, hu, hv', huv', hv'u]
      norm_num
    have ha_sq : ‖a‖ ^ 2 = 2 - 2 * r := by
      have h : ⟪a, a⟫ = ((2 - 2 * r : ℝ) : ℂ) := by
        have hv'u : ⟪v', u⟫ = (r : ℂ) := by
          rw [← inner_conj_symm, huv', Complex.conj_ofReal]
        simp only [a, inner_sub_left, inner_sub_right]
        simp only [inner_self_eq_norm_sq_to_K, hu, hv', huv', hv'u]
        push_cast
        ring
      have hre := congrArg RCLike.re h
      rw [inner_self_eq_norm_sq] at hre
      simpa using hre
    have hb_sq : ‖b‖ ^ 2 = 2 + 2 * r := by
      have h : ⟪b, b⟫ = ((2 + 2 * r : ℝ) : ℂ) := by
        have hv'u : ⟪v', u⟫ = (r : ℂ) := by
          rw [← inner_conj_symm, huv', Complex.conj_ofReal]
        simp only [b, inner_add_left, inner_add_right]
        simp only [inner_self_eq_norm_sq_to_K, hu, hv', huv', hv'u]
        push_cast
        ring
      have hre := congrArg RCLike.re h
      rw [inner_self_eq_norm_sq] at hre
      simpa using hre
    have hbessel : ‖b‖ ^ 2 * ‖⟪a, x⟫‖ ^ 2 + ‖a‖ ^ 2 * ‖⟪b, x⟫‖ ^ 2 ≤
        ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      by_cases ha0 : a = 0
      · simp [ha0]
      · by_cases hb0 : b = 0
        · simp [hb0]
        · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
          have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
          let e₁ : Vec3 := ((‖a‖⁻¹ : ℝ) : ℂ) • a
          let e₂ : Vec3 := ((‖b‖⁻¹ : ℝ) : ℂ) • b
          have he₁ : ‖e₁‖ = 1 := by
            simp [e₁, norm_smul, inv_mul_cancel₀ ha_pos.ne']
          have he₂ : ‖e₂‖ = 1 := by
            simp [e₂, norm_smul, inv_mul_cancel₀ hb_pos.ne']
          have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
            simp [e₁, e₂, hab]
          have hrem :
              ‖x - ⟪e₁, x⟫ • e₁ - ⟪e₂, x⟫ • e₂‖ ^ 2 =
                1 - ‖⟪e₁, x⟫‖ ^ 2 - ‖⟪e₂, x⟫‖ ^ 2 := by
            have hcomp :
                ⟪x - ⟪e₁, x⟫ • e₁ - ⟪e₂, x⟫ • e₂,
                 x - ⟪e₁, x⟫ • e₁ - ⟪e₂, x⟫ • e₂⟫ =
                  ((1 - ‖⟪e₁, x⟫‖ ^ 2 - ‖⟪e₂, x⟫‖ ^ 2 : ℝ) : ℂ) := by
              have he₂₁ : ⟪e₂, e₁⟫ = 0 := by rw [← inner_conj_symm, he₁₂, map_zero]
              have hx1 : ⟪x, e₁⟫ = star ⟪e₁, x⟫ := by rw [Complex.star_def, inner_conj_symm]
              have hx2 : ⟪x, e₂⟫ = star ⟪e₂, x⟫ := by rw [Complex.star_def, inner_conj_symm]
              simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                he₁₂, he₂₁, mul_zero, sub_zero]
              simp only [inner_self_eq_norm_sq_to_K, he₁, he₂, hx]
              rw [hx1, hx2]
              have n1 : ((‖⟪e₁, x⟫‖ ^ 2 : ℝ) : ℂ) = ⟪e₁, x⟫ * star ⟪e₁, x⟫ :=
                (complex_mul_star_self ⟪e₁, x⟫).symm
              have n2 : ((‖⟪e₂, x⟫‖ ^ 2 : ℝ) : ℂ) = ⟪e₂, x⟫ * star ⟪e₂, x⟫ :=
                (complex_mul_star_self ⟪e₂, x⟫).symm
              push_cast
              rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, n1, n2]
              ring
            have hre := congrArg RCLike.re hcomp
            rw [inner_self_eq_norm_sq] at hre
            simpa [-Complex.ofReal_pow] using hre
          have hbes : ‖⟪e₁, x⟫‖ ^ 2 + ‖⟪e₂, x⟫‖ ^ 2 ≤ 1 := by
            linarith [sq_nonneg ‖x - ⟪e₁, x⟫ • e₁ - ⟪e₂, x⟫ • e₂‖]
          have hsc1 : ‖⟪e₁, x⟫‖ ^ 2 = ‖⟪a, x⟫‖ ^ 2 / ‖a‖ ^ 2 := by
            have h1 : ⟪e₁, x⟫ = ((‖a‖⁻¹ : ℝ) : ℂ) * ⟪a, x⟫ := by
              simp [e₁]
            rw [h1, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
            ring
          have hsc2 : ‖⟪e₂, x⟫‖ ^ 2 = ‖⟪b, x⟫‖ ^ 2 / ‖b‖ ^ 2 := by
            have h2 : ⟪e₂, x⟫ = ((‖b‖⁻¹ : ℝ) : ℂ) * ⟪b, x⟫ := by
              simp [e₂]
            rw [h2, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow, inv_pow]
            ring
          rw [hsc1, hsc2] at hbes
          have hm := mul_le_mul_of_nonneg_left hbes (mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖b‖))
          have hpos_a : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
          have hpos_b : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 hb_pos.ne'
          calc
            ‖b‖ ^ 2 * ‖⟪a, x⟫‖ ^ 2 + ‖a‖ ^ 2 * ‖⟪b, x⟫‖ ^ 2
                = ‖a‖ ^ 2 * ‖b‖ ^ 2 * (‖⟪a, x⟫‖ ^ 2 / ‖a‖ ^ 2 + ‖⟪b, x⟫‖ ^ 2 / ‖b‖ ^ 2) := by
                  field_simp
            _ ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 * 1 := hm
            _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := mul_one _
    have hdiff_id : ‖⟪u, x⟫‖ ^ 2 - ‖⟪v', x⟫‖ ^ 2 = (star ⟪a, x⟫ * ⟪b, x⟫).re := by
      have ha_in : ⟪a, x⟫ = ⟪u, x⟫ - ⟪v', x⟫ := inner_sub_left u v' x
      have hb_in : ⟪b, x⟫ = ⟪u, x⟫ + ⟪v', x⟫ := inner_add_left u v' x
      rw [ha_in, hb_in]
      have hre :
          (star (⟪u, x⟫ - ⟪v', x⟫) * (⟪u, x⟫ + ⟪v', x⟫)).re =
            ‖⟪u, x⟫‖ ^ 2 - ‖⟪v', x⟫‖ ^ 2 := by
        have h1r : (star ⟪u, x⟫).re = ⟪u, x⟫.re := Complex.conj_re _
        have h1i : (star ⟪u, x⟫).im = -⟪u, x⟫.im := Complex.conj_im _
        have h2r : (star ⟪v', x⟫).re = ⟪v', x⟫.re := Complex.conj_re _
        have h2i : (star ⟪v', x⟫).im = -⟪v', x⟫.im := Complex.conj_im _
        simp only [star_sub, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.sub_im,
          Complex.add_im, Complex.sq_norm, Complex.normSq_apply]
        rw [h1r, h1i, h2r, h2i]
        ring
      exact hre.symm
    have hdiff : |‖⟪u, x⟫‖ ^ 2 - ‖⟪v, x⟫‖ ^ 2| ≤ Real.sqrt (1 - r ^ 2) := by
      rw [← hv'x, hdiff_id]
      have h1 : |(star ⟪a, x⟫ * ⟪b, x⟫).re| ≤ ‖star ⟪a, x⟫ * ⟪b, x⟫‖ :=
        Complex.abs_re_le_norm _
      have h2 : ‖star ⟪a, x⟫ * ⟪b, x⟫‖ = ‖⟪a, x⟫‖ * ‖⟪b, x⟫‖ := by
        rw [norm_mul, norm_star]
      have hprod_sq : (‖⟪a, x⟫‖ * ‖⟪b, x⟫‖) ^ 2 ≤ 1 - r ^ 2 := by
        by_cases ha0 : a = 0
        · have hreq : r = 1 := by
            have : 2 - 2 * r = 0 := by rw [← ha_sq, ha0, norm_zero, zero_pow (by decide)]
            linarith
          simp [ha0, hreq]
        · by_cases hb0 : b = 0
          · have hreq : r = -1 := by
              have : 2 + 2 * r = 0 := by rw [← hb_sq, hb0, norm_zero, zero_pow (by decide)]
              linarith
            linarith
          · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
            have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
            have ham : 2 * (‖b‖ * ‖⟪a, x⟫‖ * (‖a‖ * ‖⟪b, x⟫‖)) ≤
                ‖b‖ ^ 2 * ‖⟪a, x⟫‖ ^ 2 + ‖a‖ ^ 2 * ‖⟪b, x⟫‖ ^ 2 := by
              nlinarith [sq_nonneg (‖b‖ * ‖⟪a, x⟫‖ - ‖a‖ * ‖⟪b, x⟫‖)]
            have hle : (‖a‖ * ‖b‖) * (2 * (‖⟪a, x⟫‖ * ‖⟪b, x⟫‖)) ≤
                (‖a‖ * ‖b‖) * (‖a‖ * ‖b‖) := by
              linarith
            have hle' : 2 * (‖⟪a, x⟫‖ * ‖⟪b, x⟫‖) ≤ ‖a‖ * ‖b‖ :=
              le_of_mul_le_mul_left hle (mul_pos ha_pos hb_pos)
            have hsq4 : (2 * (‖⟪a, x⟫‖ * ‖⟪b, x⟫‖)) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hle' 2
            have h4 : 4 * (‖⟪a, x⟫‖ * ‖⟪b, x⟫‖) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
              nlinarith
            rw [ha_sq, hb_sq] at h4
            linarith
      have hsr : ‖⟪a, x⟫‖ * ‖⟪b, x⟫‖ ≤ Real.sqrt (1 - r ^ 2) :=
        Real.le_sqrt_of_sq_le hprod_sq
      linarith
    have hsum : ‖⟪x, u⟫‖ ^ 2 + ‖⟪x, v⟫‖ ^ 2 ≤ 1 + r := by
      rw [hxu_eq, hxv_eq, ← hv'x]
      have hpar :
          2 * (‖⟪u, x⟫‖ ^ 2 + ‖⟪v', x⟫‖ ^ 2) = ‖⟪a, x⟫‖ ^ 2 + ‖⟪b, x⟫‖ ^ 2 := by
        have ha_in : ⟪a, x⟫ = ⟪u, x⟫ - ⟪v', x⟫ := inner_sub_left u v' x
        have hb_in : ⟪b, x⟫ = ⟪u, x⟫ + ⟪v', x⟫ := inner_add_left u v' x
        rw [ha_in, hb_in, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
          Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        ring
      by_cases ha0 : a = 0
      · have hreq : r = 1 := by
          have : 2 - 2 * r = 0 := by rw [← ha_sq, ha0, norm_zero, zero_pow (by decide)]
          linarith only [this]
        have h1 : ‖⟪u, x⟫‖ ^ 2 ≤ 1 := by nlinarith only [hcsu, norm_nonneg ⟪u, x⟫]
        have h2 : ‖⟪v', x⟫‖ ^ 2 ≤ 1 := by rw [hv'x]; nlinarith only [hcsv, norm_nonneg ⟪v, x⟫]
        linarith only [h1, h2, hreq]
      · have ha_pos : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha0)
        have hba : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by rw [ha_sq, hb_sq]; linarith only [hr_pos]
        have h1 : ‖a‖ ^ 2 * ‖⟪a, x⟫‖ ^ 2 ≤ ‖b‖ ^ 2 * ‖⟪a, x⟫‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hba (sq_nonneg _)
        have hmul_sum : ‖a‖ ^ 2 * (‖⟪a, x⟫‖ ^ 2 + ‖⟪b, x⟫‖ ^ 2) ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
          linarith only [h1, hbessel]
        have hle_b : ‖⟪a, x⟫‖ ^ 2 + ‖⟪b, x⟫‖ ^ 2 ≤ ‖b‖ ^ 2 :=
          le_of_mul_le_mul_left hmul_sum ha_pos
        rw [← hpar, hb_sq] at hle_b
        linarith only [hle_b]
    exact ⟨hdiff, hsum⟩

theorem inner_capCenter_zero_eps (j r : Fin 3) :
    ‖⟪capCenter 0 j r, capCenter epsParam j r⟫‖ ^ 2 =
      (1 + Real.sqrt (1 - epsParam ^ 2)) / 2 := by
  have heps1 : 0 ≤ 1 + epsParam := by norm_num [epsParam]
  have heps2 : 0 ≤ 1 - epsParam := by norm_num [epsParam]
  have hinner :
      ⟪capCenter 0 j r, capCenter epsParam j r⟫ =
        ((Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((1 + epsParam) / 2) +
          Real.sqrt ((1 : ℝ) / 2) * Real.sqrt ((1 - epsParam) / 2) : ℝ) : ℂ) := by
    rw [inner_capCenter, capCenter_apply_self, capCenter_apply_succ]
    have ho : star (omega3 ^ (r : ℕ)) * omega3 ^ (r : ℕ) = 1 := by
      rw [complex_star_mul_self, norm_omega3_pow]
      norm_num
    calc
      (Real.sqrt ((1 + 0) / 2) : ℂ) * (Real.sqrt ((1 + epsParam) / 2) : ℂ) +
        star (omega3 ^ (r : ℕ)) * (Real.sqrt ((1 - 0) / 2) : ℂ) *
          (omega3 ^ (r : ℕ) * (Real.sqrt ((1 - epsParam) / 2) : ℂ))
          = (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt ((1 + epsParam) / 2) : ℂ) +
            (star (omega3 ^ (r : ℕ)) * omega3 ^ (r : ℕ)) *
              ((Real.sqrt (1 / 2) : ℂ) * (Real.sqrt ((1 - epsParam) / 2) : ℂ)) := by
            norm_num; ring
      _ = ((Real.sqrt (1 / 2) * Real.sqrt ((1 + epsParam) / 2) +
            Real.sqrt (1 / 2) * Real.sqrt ((1 - epsParam) / 2) : ℝ) : ℂ) := by
          rw [ho, one_mul]
          push_cast
          ring
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsq1 : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt ((1 + epsParam) / 2) ^ 2 = (1 + epsParam) / 2 :=
    Real.sq_sqrt (by linarith)
  have hsq3 : Real.sqrt ((1 - epsParam) / 2) ^ 2 = (1 - epsParam) / 2 :=
    Real.sq_sqrt (by linarith)
  have hmul :
      Real.sqrt ((1 + epsParam) / 2) * Real.sqrt ((1 - epsParam) / 2) =
        Real.sqrt (1 - epsParam ^ 2) / 2 := by
    rw [← Real.sqrt_mul (by linarith)]
    have hlin : ((1 + epsParam) / 2) * ((1 - epsParam) / 2) = (1 - epsParam ^ 2) / 4 := by ring
    rw [hlin, Real.sqrt_div (by norm_num [epsParam]), show Real.sqrt 4 = 2 by norm_num]
  calc
    (Real.sqrt (1 / 2) * Real.sqrt ((1 + epsParam) / 2) +
        Real.sqrt (1 / 2) * Real.sqrt ((1 - epsParam) / 2)) ^ 2
        = Real.sqrt (1 / 2) ^ 2 *
            (Real.sqrt ((1 + epsParam) / 2) ^ 2 + Real.sqrt ((1 - epsParam) / 2) ^ 2 +
              2 * (Real.sqrt ((1 + epsParam) / 2) * Real.sqrt ((1 - epsParam) / 2))) := by ring
    _ = (1 / 2 : ℝ) * ((1 + epsParam) / 2 + (1 - epsParam) / 2 +
          2 * (Real.sqrt (1 - epsParam ^ 2) / 2)) := by rw [hsq1, hsq2, hsq3, hmul]
    _ = (1 + Real.sqrt (1 - epsParam ^ 2)) / 2 := by ring

theorem capScore_zero_sub_eps_le (j r : Fin 3) {x : Vec3} (hx : ‖x‖ = 1) :
    |capScore 0 j r x - capScore epsParam j r x| ≤ epsParam := by
  have hc0 : ‖capCenter 0 j r‖ = 1 := norm_capCenter (by norm_num) (by norm_num) j r
  have hce : ‖capCenter epsParam j r‖ = 1 :=
    norm_capCenter (by norm_num [epsParam]) (by norm_num [epsParam]) j r
  have hdiff := (unit_pair_diff_and_sum_bound hc0 hce hx).1
  rw [inner_capCenter_zero_eps] at hdiff
  have hsub : 1 - (1 + Real.sqrt (1 - epsParam ^ 2)) / 2 =
      (1 - Real.sqrt (1 - epsParam ^ 2)) / 2 := by ring
  rw [hsub] at hdiff
  have hsqrt_le : Real.sqrt ((1 - Real.sqrt (1 - epsParam ^ 2)) / 2) ≤ epsParam := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num [epsParam], ?_⟩
    have hsq : (1 - 2 * epsParam ^ 2) ^ 2 ≤ 1 - epsParam ^ 2 := by
      norm_num [epsParam]
    have hle : 1 - 2 * epsParam ^ 2 ≤ Real.sqrt (1 - epsParam ^ 2) :=
      Real.le_sqrt_of_sq_le hsq
    linarith
  exact hdiff.trans hsqrt_le

/-! ## Excluding One Low Score Per Coordinate Pair (`Mᴴ * M` Lower Bound) -/

theorem row_matrix_score_lower_bound (r : Fin 3 → Fin 3) {x : Vec3} (hx : ‖x‖ = 1) :
    (1 : ℝ) / 72 ≤ ∑ j : Fin 3, capScore 0 j (r j) x := by
  let M : Mat3 := fun j k => star (capCenter 0 j (r j) k)
  let H : Mat3 := Mᴴ * M
  have hH_herm : H.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self M
  have hdetM_sq : (1 : ℝ) / 8 ≤ ‖M.det‖ ^ 2 := by
    let s : ℂ := star (omega3 ^ ((r 0 : ℕ) + (r 1 : ℕ) + (r 2 : ℕ)))
    have hM00 : M 0 0 = (Real.sqrt (1 / 2) : ℂ) := by
      dsimp [M]; rw [capCenter_apply_self]; norm_num
    have hM01 : M 0 1 = star (omega3 ^ (r 0 : ℕ)) * (Real.sqrt (1 / 2) : ℂ) := by
      dsimp [M]; rw [show (1 : Fin 3) = 0 + 1 from rfl, capCenter_apply_succ]; norm_num
    have hM02 : M 0 2 = 0 := by
      dsimp [M]; rw [show (2 : Fin 3) = 0 + 2 from rfl, capCenter_apply_add_two]; simp
    have hM10 : M 1 0 = 0 := by
      dsimp [M]; rw [show (0 : Fin 3) = (1 : Fin 3) + 2 from rfl, capCenter_apply_add_two]; simp
    have hM11 : M 1 1 = (Real.sqrt (1 / 2) : ℂ) := by
      dsimp [M]; rw [capCenter_apply_self]; norm_num
    have hM12 : M 1 2 = star (omega3 ^ (r 1 : ℕ)) * (Real.sqrt (1 / 2) : ℂ) := by
      dsimp [M]; rw [show (2 : Fin 3) = (1 : Fin 3) + 1 from rfl, capCenter_apply_succ]; norm_num
    have hM20 : M 2 0 = star (omega3 ^ (r 2 : ℕ)) * (Real.sqrt (1 / 2) : ℂ) := by
      dsimp [M]; rw [show (0 : Fin 3) = (2 : Fin 3) + 1 from rfl, capCenter_apply_succ]; norm_num
    have hM21 : M 2 1 = 0 := by
      dsimp [M]; rw [show (1 : Fin 3) = (2 : Fin 3) + 2 from rfl, capCenter_apply_add_two]; simp
    have hM22 : M 2 2 = (Real.sqrt (1 / 2) : ℂ) := by
      dsimp [M]; rw [capCenter_apply_self]; norm_num
    have hdet : M.det = (Real.sqrt (1 / 2) : ℂ) ^ 3 * (1 + s) := by
      rw [Matrix.det_fin_three, hM00, hM01, hM02, hM10, hM11, hM12, hM20, hM21, hM22]
      have hs : s = star (omega3 ^ (r 0 : ℕ)) * star (omega3 ^ (r 1 : ℕ)) *
          star (omega3 ^ (r 2 : ℕ)) := by
        dsimp [s]
        simp only [pow_add, map_mul]
      rw [hs]
      ring
    have hrt3 : ‖(Real.sqrt (1 / 2) : ℂ) ^ 3‖ ^ 2 = (1 / 8 : ℝ) := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
      calc
        (Real.sqrt (1 / 2) ^ 3) ^ 2 = (Real.sqrt (1 / 2) ^ 2) ^ 3 := by ring
        _ = (1 / 2) ^ 3 := by rw [hsq]
        _ = 1 / 8 := by norm_num
    have hs1 : (1 : ℝ) ≤ ‖1 + s‖ ^ 2 := by
      let m : ℕ := ((r 0 : ℕ) + (r 1 : ℕ) + (r 2 : ℕ)) % 3
      have hm_lt : m < 3 := Nat.mod_lt _ (by norm_num)
      have hpow : omega3 ^ ((r 0 : ℕ) + (r 1 : ℕ) + (r 2 : ℕ)) = omega3 ^ m := by
        have hdiv : (r 0 : ℕ) + (r 1 : ℕ) + (r 2 : ℕ) =
            3 * (((r 0 : ℕ) + (r 1 : ℕ) + (r 2 : ℕ)) / 3) + m :=
          (Nat.div_add_mod _ 3).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, omega3_cubed, one_pow, one_mul]
      have hs_eq : s = star (omega3 ^ m) := by dsimp [s]; rw [hpow]
      rw [hs_eq]
      interval_cases m
      · norm_num
      · rw [pow_one, omega3_eq, Complex.sq_norm, Complex.normSq_apply]
        have hcr : (star ({ re := -1 / 2, im := Real.sqrt 3 / 2 } : ℂ)).re = -1 / 2 :=
          Complex.conj_re _
        have hci : (star ({ re := -1 / 2, im := Real.sqrt 3 / 2 } : ℂ)).im = -(Real.sqrt 3 / 2) :=
          Complex.conj_im _
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
        rw [hcr, hci]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      · rw [omega3_sq_eq, Complex.sq_norm, Complex.normSq_apply]
        have hcr : (star ({ re := -1 / 2, im := -(Real.sqrt 3 / 2) } : ℂ)).re = -1 / 2 :=
          Complex.conj_re _
        have hci : (star ({ re := -1 / 2, im := -(Real.sqrt 3 / 2) } : ℂ)).im =
            -(-(Real.sqrt 3 / 2)) := Complex.conj_im _
        simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
        rw [hcr, hci]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [hdet, norm_mul, mul_pow, hrt3]
    nlinarith
  have htr_re : ∑ i : Fin 3, hH_herm.eigenvalues i = 3 := by
    have htr_eq : H.trace = ∑ i : Fin 3, (hH_herm.eigenvalues i : ℂ) := by
      conv_lhs => rw [hH_herm.spectral_theorem, Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul,
        Matrix.trace_diagonal]
      simp [Function.comp_apply]
    have htr_M : H.trace = 3 := by
      have hrows : ∀ j : Fin 3, ∑ k : Fin 3, M j k * star (M j k) = 1 := fun j => by
        have hc : ‖capCenter 0 j (r j)‖ = 1 :=
          norm_capCenter (by norm_num) (by norm_num) j (r j)
        have hn := norm_sq_vec3_complex (capCenter 0 j (r j))
        rw [hc] at hn
        norm_num at hn
        rw [hn]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [M, mul_comm]
      calc
        H.trace = ∑ k : Fin 3, ∑ j : Fin 3, star (M j k) * M j k := by
          simp [H, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        _ = ∑ j : Fin 3, ∑ k : Fin 3, M j k * star (M j k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        _ = 3 := by
          simp_rw [hrows]
          norm_num
    rw [htr_M] at htr_eq
    have hre := congrArg Complex.re htr_eq
    simpa [Complex.re_sum] using hre.symm
  have hdet_prod : ∏ i : Fin 3, hH_herm.eigenvalues i = ‖M.det‖ ^ 2 := by
    have hd1 : H.det = ∏ i : Fin 3, (hH_herm.eigenvalues i : ℂ) :=
      hH_herm.det_eq_prod_eigenvalues
    have hd2 : H.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ) := by
      rw [show H = Mᴴ * M from rfl, Matrix.det_mul, Matrix.det_conjTranspose]
      change star (M.det) * M.det = ((‖M.det‖ ^ 2 : ℝ) : ℂ)
      rw [complex_star_mul_self]
    rw [hd2] at hd1
    have hre := congrArg Complex.re hd1
    have hre' : ‖M.det‖ ^ 2 = ∏ i : Fin 3, hH_herm.eigenvalues i := by
      simpa [← Complex.ofReal_pow, ← Complex.ofReal_prod] using hre
    exact hre'.symm
  have hquad_eq : ∀ y : Vec3,
      ((∑ j : Fin 3, capScore 0 j (r j) y : ℝ) : ℂ) = ⟪y, WithLp.toLp 2 (H *ᵥ y.ofLp)⟫ := by
    intro y
    have hs1 :
        ((∑ j : Fin 3, capScore 0 j (r j) y : ℝ) : ℂ) =
          ∑ j : Fin 3, star (⟪capCenter 0 j (r j), y⟫) * ⟪capCenter 0 j (r j), y⟫ := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [capScore, complex_star_mul_self]
    have hMy : ∀ j : Fin 3, ⟪capCenter 0 j (r j), y⟫ = (M *ᵥ y.ofLp) j := fun j => by
      simp [M, inner_vec3_eq, Matrix.mulVec, dotProduct]
    simp_rw [hMy] at hs1
    have hR : ⟪y, WithLp.toLp 2 (H *ᵥ y.ofLp)⟫ =
        ∑ k : Fin 3, ∑ l : Fin 3, ∑ j : Fin 3,
          star (y.ofLp k) * (star (M j k) * M j l * y.ofLp l) := by
      rw [inner_vec3_eq]
      simp only [H, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
    rw [hs1, hR]
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  let b := hH_herm.eigenvectorBasis
  have hspec_inner : ∀ y : Vec3,
      ⟪y, WithLp.toLp 2 (H *ᵥ y.ofLp)⟫ =
        ∑ i : Fin 3, (hH_herm.eigenvalues i : ℂ) * ((‖⟪b i, y⟫‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have hy_repr : y = ∑ i : Fin 3, ⟪b i, y⟫ • b i := (b.sum_repr' y).symm
    have hHy : WithLp.toLp 2 (H *ᵥ y.ofLp) =
        ∑ i : Fin 3, (⟪b i, y⟫ * (hH_herm.eigenvalues i : ℂ)) • b i := by
      have hlin : (WithLp.toLp 2 (H *ᵥ y.ofLp) : Vec3) =
          Matrix.toEuclideanLin H y := rfl
      rw [hlin]
      conv_lhs => rw [hy_repr, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have hmul : Matrix.toEuclideanLin H (b i) = (hH_herm.eigenvalues i : ℂ) • b i := by
        ext k
        have hmv := congrFun (hH_herm.mulVec_eigenvectorBasis i) k
        simpa [b] using hmv
      rw [hmul, smul_smul]
    rw [hHy, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right]
    have hyb : ⟪y, b i⟫ = star ⟪b i, y⟫ := by rw [Complex.star_def, inner_conj_symm]
    rw [hyb]
    have hnorm : ((‖⟪b i, y⟫‖ ^ 2 : ℝ) : ℂ) = ⟪b i, y⟫ * star ⟪b i, y⟫ :=
      (complex_mul_star_self ⟪b i, y⟫).symm
    rw [hnorm]
    ring
  have heig_nonneg : ∀ i : Fin 3, 0 ≤ hH_herm.eigenvalues i := fun i => by
    have hq := congrArg Complex.re (hquad_eq (b i))
    rw [hspec_inner (b i)] at hq
    have horth : ∀ k : Fin 3, ‖⟪b k, b i⟫‖ ^ 2 = if k = i then 1 else 0 := fun k => by
      by_cases hki : k = i
      · subst hki; simp [b.orthonormal.norm_eq_one]
      · simp [hki, b.orthonormal.2 hki]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hq
    simp_rw [horth] at hq
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hq
    rw [← hq]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have heig_le : ∀ i : Fin 3, hH_herm.eigenvalues i ≤ 3 := fun i => by
    have hle := Finset.single_le_sum (fun k _ => heig_nonneg k) (Finset.mem_univ i)
    linarith
  have heig_lb : ∀ i : Fin 3, (1 : ℝ) / 72 ≤ hH_herm.eigenvalues i := fun i => by
    rw [Fin.prod_univ_three] at hdet_prod
    have h0 := heig_nonneg 0; have h1 := heig_nonneg 1; have h2 := heig_nonneg 2
    have hb0 := heig_le 0; have hb1 := heig_le 1; have hb2 := heig_le 2
    let e0 := hH_herm.eigenvalues 0
    let e1 := hH_herm.eigenvalues 1
    let e2 := hH_herm.eigenvalues 2
    have hprod_lb : (1 : ℝ) / 8 ≤ e0 * e1 * e2 := by linarith
    fin_cases i
    · have h12 : e1 * e2 ≤ 9 := by nlinarith only [h1, h2, hb1, hb2]
      have hm : e0 * e1 * e2 ≤ e0 * 9 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h12 h0
      change (1 : ℝ) / 72 ≤ e0; linarith only [hprod_lb, hm]
    · have h02 : e0 * e2 ≤ 9 := by nlinarith only [h0, h2, hb0, hb2]
      have hm : e0 * e1 * e2 ≤ e1 * 9 := by
        calc e0 * e1 * e2 = e1 * (e0 * e2) := by ring
          _ ≤ e1 * 9 := mul_le_mul_of_nonneg_left h02 h1
      change (1 : ℝ) / 72 ≤ e1; linarith only [hprod_lb, hm]
    · have h01 : e0 * e1 ≤ 9 := by nlinarith only [h0, h1, hb0, hb1]
      have hm : e0 * e1 * e2 ≤ e2 * 9 := by
        rw [mul_comm (e0 * e1) e2]; exact mul_le_mul_of_nonneg_left h01 h2
      change (1 : ℝ) / 72 ≤ e2; linarith only [hprod_lb, hm]
  have hx_sum : ∑ i : Fin 3, ‖⟪b i, x⟫‖ ^ 2 = 1 := by
    have hp := b.sum_sq_norm_inner_right x
    simpa [hx] using hp
  have hreal : ∑ j : Fin 3, capScore 0 j (r j) x =
      ∑ i : Fin 3, hH_herm.eigenvalues i * ‖⟪b i, x⟫‖ ^ 2 := by
    have hq := hquad_eq x
    rw [hspec_inner x] at hq
    have hre := congrArg Complex.re hq
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
  rw [hreal]
  calc
    (1 : ℝ) / 72 = ∑ i : Fin 3, ((1 : ℝ) / 72) * ‖⟪b i, x⟫‖ ^ 2 := by
      rw [← Finset.mul_sum, hx_sum, mul_one]
    _ ≤ ∑ i : Fin 3, hH_herm.eigenvalues i * ‖⟪b i, x⟫‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact mul_le_mul_of_nonneg_right (heig_lb i) (sq_nonneg _)

theorem sum_two_capScores_pair_lb {k r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) (x : Vec3) :
    (‖x k‖ ^ 2 + ‖x (k + 1)‖ ^ 2) / 2 ≤ capScore 0 k r₁ x + capScore 0 k r₂ x := by
  have hsum :
      ∑ r : Fin 3, capScore 0 k r x = 3 * (‖x k‖ ^ 2 + ‖x (k + 1)‖ ^ 2) / 2 :=
    sum_capScore_zero_pair k x
  have hcard : ∃ r₃ : Fin 3, r₃ ≠ r₁ ∧ r₃ ≠ r₂ := by
    fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hne | decide
  obtain ⟨r₃, hr₃₁, hr₃₂⟩ := hcard
  have hsplit : ∑ r : Fin 3, capScore 0 k r x =
      capScore 0 k r₁ x + capScore 0 k r₂ x + capScore 0 k r₃ x := by
    fin_cases r₁ <;> fin_cases r₂ <;> fin_cases r₃ <;>
      first
      | exact absurd rfl hne
      | exact absurd rfl hr₃₁
      | exact absurd rfl hr₃₂
      | (simp [Fin.sum_univ_three]; try ring)
  have h3ub : capScore 0 k r₃ x ≤ ‖x k‖ ^ 2 + ‖x (k + 1)‖ ^ 2 := by
    have hin : ⟪capCenter 0 k r₃, x⟫ =
        (Real.sqrt (1 / 2) : ℂ) * (x k + star (omega3 ^ (r₃ : ℕ)) * x (k + 1)) := by
      rw [inner_capCenter]; norm_num; ring
    rw [capScore, hin, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by norm_num)]
    have htri : ‖x k + star (omega3 ^ (r₃ : ℕ)) * x (k + 1)‖ ^ 2 ≤
        (‖x k‖ + ‖x (k + 1)‖) ^ 2 := by
      have h1 : ‖x k + star (omega3 ^ (r₃ : ℕ)) * x (k + 1)‖ ≤ ‖x k‖ + ‖x (k + 1)‖ := by
        calc
          ‖x k + star (omega3 ^ (r₃ : ℕ)) * x (k + 1)‖
              ≤ ‖x k‖ + ‖star (omega3 ^ (r₃ : ℕ)) * x (k + 1)‖ := norm_add_le _ _
          _ = ‖x k‖ + ‖x (k + 1)‖ := by
              rw [norm_mul, norm_star, norm_omega3_pow, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x k‖ - ‖x (k + 1)‖)]
  linarith

/-! ## Three-Phase Cross Term & Final Contradiction -/

theorem exists_phase_re_ge (z : ℂ) :
    ∃ r : Fin 3, ‖z‖ ≤ 2 * (star (omega3 ^ (r : ℕ)) * z).re := by
  have h0 : (star (omega3 ^ ((0 : Fin 3) : ℕ)) * z).re = z.re := by simp
  have h1 : (star (omega3 ^ ((1 : Fin 3) : ℕ)) * z).re = (-z.re + Real.sqrt 3 * z.im) / 2 := by
    have hcr : (star omega3).re = -1 / 2 := by
      rw [Complex.star_def, Complex.conj_re, omega3_eq]
    have hci : (star omega3).im = -(Real.sqrt 3 / 2) := by
      rw [Complex.star_def, Complex.conj_im, omega3_eq]
    simp only [Fin.val_one, pow_one, Complex.mul_re]
    rw [hcr, hci]
    ring
  have h2 : (star (omega3 ^ ((2 : Fin 3) : ℕ)) * z).re = (-z.re - Real.sqrt 3 * z.im) / 2 := by
    have hcr : (star (omega3 ^ 2)).re = -1 / 2 := by
      rw [Complex.star_def, Complex.conj_re, omega3_sq_eq]
    have hci : (star (omega3 ^ 2)).im = -(-(Real.sqrt 3 / 2)) := by
      rw [Complex.star_def, Complex.conj_im, omega3_sq_eq]
    simp only [Fin.val_two, Complex.mul_re]
    rw [hcr, hci]
    ring
  have hz_norm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  by_cases hre0 : ‖z‖ ≤ 2 * z.re
  · exact ⟨0, by simpa [h0] using hre0⟩
  · have hkey : ‖z‖ ≤ -z.re + Real.sqrt 3 * |z.im| := by
      have hsq_rhs : ‖z‖ ^ 2 ≤ (-z.re + Real.sqrt 3 * |z.im|) ^ 2 ∧
          0 ≤ -z.re + Real.sqrt 3 * |z.im| := by
        rcases le_or_gt z.re 0 with hle0 | hgt0
        · have hterm1 : 0 ≤ -z.re * (Real.sqrt 3 * |z.im|) :=
            mul_nonneg (neg_nonneg.mpr hle0) (mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg z.im))
          have hterm2 : (Real.sqrt 3 * |z.im|) ^ 2 = 3 * z.im ^ 2 := by
            calc
              (Real.sqrt 3 * |z.im|) ^ 2 = Real.sqrt 3 ^ 2 * |z.im| ^ 2 := by ring
              _ = 3 * z.im ^ 2 := by rw [hsq3, sq_abs]
          have hexp : (-z.re + Real.sqrt 3 * |z.im|) ^ 2 =
              z.re ^ 2 + (Real.sqrt 3 * |z.im|) ^ 2 + 2 * (-z.re * (Real.sqrt 3 * |z.im|)) := by ring
          refine ⟨?_, ?_⟩
          · linarith only [hz_norm, hterm1, hterm2, hexp, sq_nonneg z.im]
          · nlinarith only [hle0, abs_nonneg z.im, Real.sqrt_nonneg 3]
        · have hlt : 2 * z.re < ‖z‖ := lt_of_not_ge hre0
          have h4 : 3 * z.re ^ 2 < |z.im| ^ 2 := by
            have hsq4 : (2 * z.re) ^ 2 < ‖z‖ ^ 2 := by nlinarith only [hlt, hgt0]
            nlinarith only [hsq4, hz_norm, sq_abs z.im]
          have hsqrt : Real.sqrt 3 * z.re < |z.im| := by
            nlinarith only [h4, hsq3, Real.sqrt_nonneg 3, abs_nonneg z.im, hgt0]
          have hge1 : 1 ≤ Real.sqrt 3 := by nlinarith only [hsq3, Real.sqrt_nonneg 3]
          have h1z : z.re ≤ Real.sqrt 3 * z.re := le_mul_of_one_le_left hgt0.le hge1
          have h2z : |z.im| ≤ Real.sqrt 3 * |z.im| := le_mul_of_one_le_left (abs_nonneg _) hge1
          refine ⟨?_, by linarith only [hsqrt, h1z, h2z]⟩
          nlinarith only [hsqrt, abs_nonneg z.im, Real.sqrt_nonneg 3, sq_abs z.im, hsq3, hz_norm]
      nlinarith only [hsq_rhs.1, hsq_rhs.2, norm_nonneg z]
    by_cases him : 0 ≤ z.im
    · refine ⟨1, ?_⟩
      rw [h1]
      rw [abs_of_nonneg him] at hkey
      linarith only [hkey]
    · refine ⟨2, ?_⟩
      rw [h2]
      rw [abs_of_neg (lt_of_not_ge him)] at hkey
      linarith only [hkey]

theorem axis_neighborhood_score_lb {j : Fin 3} {x : Vec3} (hx : ‖x‖ = 1)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) (hd_eq : d ^ 2 = 1 - ‖x j‖ ^ 2) :
    ∃ j' r' : Fin 3, 1 / 2 + d / 8 ≤ capScore 0 j' r' x := by
  have hnorm_sum : ‖x j‖ ^ 2 + ‖x (j + 1)‖ ^ 2 + ‖x (j + 2)‖ ^ 2 = 1 := by
    rw [← sum_fin3_rot (fun k => ‖x k‖ ^ 2) j, ← norm_sq_vec3, hx, one_pow]
  have hd_pair : d ^ 2 = ‖x (j + 1)‖ ^ 2 + ‖x (j + 2)‖ ^ 2 := by linarith
  have hxj_eq : ‖x j‖ = Real.sqrt (1 - d ^ 2) := by
    have h : ‖x j‖ ^ 2 = 1 - d ^ 2 := by linarith
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  have hpair_ge : ∀ (j' : Fin 3) (y : ℂ),
      (y = x (j' + 1) ∧ x j' = x j ∨ y = x j' ∧ x (j' + 1) = x j) →
      ∃ r' : Fin 3, (1 - d ^ 2 + ‖y‖ ^ 2 + Real.sqrt (1 - d ^ 2) * ‖y‖) / 2 ≤ capScore 0 j' r' x := by
    intro j' y hy_eq
    obtain ⟨r', hr'⟩ := exists_phase_re_ge (star (x j') * x (j' + 1))
    refine ⟨r', ?_⟩
    rw [capScore_zero_eq]
    have hzn : ‖star (x j') * x (j' + 1)‖ = ‖x j'‖ * ‖x (j' + 1)‖ := by
      rw [norm_mul, norm_star]
    have hprod : ‖x j'‖ * ‖x (j' + 1)‖ = Real.sqrt (1 - d ^ 2) * ‖y‖ := by
      rcases hy_eq with ⟨rfl, hx1⟩ | ⟨rfl, hx2⟩
      · rw [hx1, hxj_eq]
      · rw [hx2, hxj_eq, mul_comm]
    have hsqsum : ‖x j'‖ ^ 2 + ‖x (j' + 1)‖ ^ 2 = 1 - d ^ 2 + ‖y‖ ^ 2 := by
      rcases hy_eq with ⟨rfl, hx1⟩ | ⟨rfl, hx2⟩
      · rw [hx1]; linarith
      · rw [hx2]; linarith
    linarith
  have halg : ∀ y : ℝ, d / Real.sqrt 2 ≤ y →
      1 / 2 + d / 8 ≤ (1 - d ^ 2 + y ^ 2 + Real.sqrt (1 - d ^ 2) * y) / 2 := by
    intro y hy
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_lb : 1 / 2 ≤ Real.sqrt (1 - d ^ 2) / Real.sqrt 2 := by
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : 1 / 2 ≤ 1 - d ^ 2 := by nlinarith
      have hle : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - d ^ 2) := Real.sqrt_le_sqrt hsq
      have h12 : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [h12] at hle
      have hmul := div_le_div_of_nonneg_right hle hs2_pos.le
      have hdiv : (1 / Real.sqrt 2) / Real.sqrt 2 = 1 / 2 := by
        rw [div_div, ← pow_two, hsq2]
      linarith [hdiv]
    have hy_nonneg : 0 ≤ y := le_trans (div_nonneg hd0 (Real.sqrt_nonneg 2)) hy
    have hy_sq : d ^ 2 / 2 ≤ y ^ 2 := by
      have h : (d / Real.sqrt 2) ^ 2 ≤ y ^ 2 := by
        nlinarith [div_nonneg hd0 (Real.sqrt_nonneg 2)]
      rwa [div_pow, hsq2] at h
    have hcross : d / 2 ≤ Real.sqrt (1 - d ^ 2) * y := by
      calc
        d / 2 = (1 / 2) * d := by ring
        _ ≤ (Real.sqrt (1 - d ^ 2) / Real.sqrt 2) * d :=
            mul_le_mul_of_nonneg_right hs_lb hd0
        _ = Real.sqrt (1 - d ^ 2) * (d / Real.sqrt 2) := by ring
        _ ≤ Real.sqrt (1 - d ^ 2) * y :=
            mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _)
    nlinarith
  by_cases h12 : ‖x (j + 1)‖ ≥ ‖x (j + 2)‖
  · have hy : d / Real.sqrt 2 ≤ ‖x (j + 1)‖ := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq : d ^ 2 / 2 ≤ ‖x (j + 1)‖ ^ 2 := by
        nlinarith [norm_nonneg (x (j + 1)), norm_nonneg (x (j + 2))]
      have hs : Real.sqrt (d ^ 2 / 2) ≤ ‖x (j + 1)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hd0] at hs
    obtain ⟨r', hr'⟩ := hpair_ge j (x (j + 1)) (Or.inl ⟨rfl, rfl⟩)
    exact ⟨j, r', (halg ‖x (j + 1)‖ hy).trans hr'⟩
  · have h21 : ‖x (j + 1)‖ ≤ ‖x (j + 2)‖ := le_of_not_ge h12
    have hy : d / Real.sqrt 2 ≤ ‖x (j + 2)‖ := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq : d ^ 2 / 2 ≤ ‖x (j + 2)‖ ^ 2 := by
        nlinarith [norm_nonneg (x (j + 1)), norm_nonneg (x (j + 2))]
      have hs : Real.sqrt (d ^ 2 / 2) ≤ ‖x (j + 2)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hd0] at hs
    have hsucc : (j + 2) + 1 = j := by fin_cases j <;> decide
    obtain ⟨r', hr'⟩ := hpair_ge (j + 2) (x (j + 2)) (Or.inr ⟨rfl, by rw [hsucc]⟩)
    exact ⟨j + 2, r', (halg ‖x (j + 2)‖ hy).trans hr'⟩

theorem sum_capScore_eps_pair (j : Fin 3) (x : Vec3) :
    ∑ r : Fin 3, capScore epsParam j r x =
      3 * ((1 + epsParam) * ‖x j‖ ^ 2 + (1 - epsParam) * ‖x (j + 1)‖ ^ 2) / 2 := by
  let u : ℂ := (Real.sqrt ((1 + epsParam) / 2) : ℂ) * x j
  let v : ℂ := (Real.sqrt ((1 - epsParam) / 2) : ℂ) * x (j + 1)
  have hterm : ∀ r : Fin 3,
      capScore epsParam j r x =
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (star (omega3 ^ (r : ℕ)) * (star u * v)).re := fun r => by
    have hin : ⟪capCenter epsParam j r, x⟫ = u + star (omega3 ^ (r : ℕ)) * v := by
      rw [inner_capCenter]
      dsimp [u, v]
      ring
    rw [capScore, hin, norm_sq_eq_re_star_mul_self]
    have hp :
        star (u + star (omega3 ^ (r : ℕ)) * v) * (u + star (omega3 ^ (r : ℕ)) * v) =
          star u * u + (omega3 ^ (r : ℕ) * star (omega3 ^ (r : ℕ))) * (star v * v) +
            (star (omega3 ^ (r : ℕ)) * (star u * v) +
              star (star (omega3 ^ (r : ℕ)) * (star u * v))) := by
      simp only [star_add, star_mul, star_star]
      ring
    have ho : omega3 ^ (r : ℕ) * star (omega3 ^ (r : ℕ)) = 1 := by
      rw [complex_mul_star_self, norm_omega3_pow]; norm_num
    have hu_re : (star u * u).re = ‖u‖ ^ 2 := (norm_sq_eq_re_star_mul_self u).symm
    have hv_re : (star v * v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_star_mul_self v).symm
    have hcw : ∀ c : ℂ, (star c).re = c.re := Complex.conj_re
    rw [hp, ho, one_mul, Complex.add_re, Complex.add_re, Complex.add_re, hu_re, hv_re, hcw]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hre : ∑ r : Fin 3, (star (omega3 ^ (r : ℕ)) * (star u * v)).re = 0 := by
    rw [← Complex.re_sum, ← Finset.sum_mul, sum_star_omega3_pow, zero_mul, Complex.zero_re]
  have hun : ‖u‖ ^ 2 = (1 + epsParam) / 2 * ‖x j‖ ^ 2 := by
    dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num [epsParam])]
  have hvn : ‖v‖ ^ 2 = (1 - epsParam) / 2 * ‖x (j + 1)‖ ^ 2 := by
    dsimp [v]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num [epsParam])]
  rw [hre, hun, hvn]
  ring

/-- Main covering theorem: every unit vector `x ∈ ℂ³` exceeds `τ` on some perturbed cap center. -/
theorem exists_capScore_gt_tau {x : Vec3} (hx : ‖x‖ = 1) :
    ∃ j r : Fin 3, tauParam < capScore epsParam j r x := by
  by_contra hle
  push Not at hle
  have hub : ∀ j r : Fin 3, capScore 0 j r x ≤ 1 / 2 + etaParam := fun j r => by
    have hd := (abs_le.mp (capScore_zero_sub_eps_le j r hx)).2
    have htau : tauParam + epsParam = 1 / 2 + etaParam := by
      norm_num [tauParam, etaParam, epsParam]
    linarith [hle j r]
  have hsum1 : ∑ j : Fin 3, ∑ r : Fin 3, capScore 0 j r x = 3 := sum_baseline_scores hx
  have hsum2 : ∑ j : Fin 3, ∑ r : Fin 3, capScore 0 j r x ^ 2 = 3 / 2 :=
    sum_sq_baseline_scores hx
  have hprod_sum :
      ∑ j : Fin 3, ∑ r : Fin 3,
        capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) = 3 * etaParam := by
    have hid : ∀ j r : Fin 3,
        capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) =
          (1 / 2 + etaParam) * capScore 0 j r x - capScore 0 j r x ^ 2 := fun j r => by ring
    simp_rw [hid, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, hsum2]
    ring
  have hterm_nonneg : ∀ j r : Fin 3,
      0 ≤ capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) := fun j r =>
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hub j r))
  have hterm_le : ∀ j r : Fin 3,
      capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) ≤ 3 * etaParam := fun j r => by
    have hinner : capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) ≤
        ∑ r' : Fin 3, capScore 0 j r' x * (1 / 2 + etaParam - capScore 0 j r' x) :=
      Finset.single_le_sum (fun r' _ => hterm_nonneg j r') (Finset.mem_univ r)
    have houter : (∑ r' : Fin 3, capScore 0 j r' x * (1 / 2 + etaParam - capScore 0 j r' x)) ≤
        ∑ j' : Fin 3, ∑ r' : Fin 3,
          capScore 0 j' r' x * (1 / 2 + etaParam - capScore 0 j' r' x) :=
      Finset.single_le_sum
        (fun j' _ => Finset.sum_nonneg fun r' _ => hterm_nonneg j' r') (Finset.mem_univ j)
    linarith
  have hlow_dich : ∀ j r : Fin 3,
      capScore 0 j r x ≤ 1 / 4 → capScore 0 j r x ≤ 12 * etaParam := fun j r hp => by
    have h1 : 1 / 4 ≤ 1 / 2 + etaParam - capScore 0 j r x := by
      have : 0 ≤ etaParam := by norm_num [etaParam, epsParam]
      linarith
    have hp0 : 0 ≤ capScore 0 j r x := sq_nonneg _
    have hmul : capScore 0 j r x * (1 / 4) ≤
        capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) :=
      mul_le_mul_of_nonneg_left h1 hp0
    have h2 := hterm_le j r
    linarith
  have hhigh_dich : ∀ j r : Fin 3,
      1 / 4 < capScore 0 j r x → 1 / 2 - 11 * etaParam ≤ capScore 0 j r x := fun j r hp => by
    have hrem_nn : 0 ≤ 1 / 2 + etaParam - capScore 0 j r x := sub_nonneg.mpr (hub j r)
    have hmul : (1 / 4) * (1 / 2 + etaParam - capScore 0 j r x) ≤
        capScore 0 j r x * (1 / 2 + etaParam - capScore 0 j r x) :=
      mul_le_mul_of_nonneg_right hp.le hrem_nn
    have h2 := hterm_le j r
    linarith
  let S_low : Finset (Fin 3 × Fin 3) :=
    Finset.univ.filter fun jr => capScore 0 jr.1 jr.2 x ≤ 1 / 4
  have hlow_card : 3 ≤ S_low.card := by
    by_contra hlt
    have hle2 : S_low.card ≤ 2 := by omega
    let S_high : Finset (Fin 3 × Fin 3) := Finset.univ \ S_low
    have hhigh_card : 7 ≤ S_high.card := by
      have hc := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 3 × Fin 3)) S_low
      have huniv : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
      have hinter : (Finset.univ ∩ S_low) = S_low := Finset.univ_inter S_low
      rw [hinter, huniv] at hc
      dsimp [S_high]
      omega
    have hsum_high : ∑ jr ∈ S_high, capScore 0 jr.1 jr.2 x ≤ 3 := by
      calc
        ∑ jr ∈ S_high, capScore 0 jr.1 jr.2 x
            ≤ ∑ jr : Fin 3 × Fin 3, capScore 0 jr.1 jr.2 x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun jr _ _ => sq_nonneg _
        _ = 3 := by
          rw [Fintype.sum_prod_type]
          exact hsum1
    have hsum_high_lb : (S_high.card : ℝ) * (1 / 2 - 11 * etaParam) ≤
        ∑ jr ∈ S_high, capScore 0 jr.1 jr.2 x := by
      calc
        (S_high.card : ℝ) * (1 / 2 - 11 * etaParam)
            = ∑ _jr ∈ S_high, (1 / 2 - 11 * etaParam) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ jr ∈ S_high, capScore 0 jr.1 jr.2 x := by
            refine Finset.sum_le_sum fun jr hjr => hhigh_dich jr.1 jr.2 ?_
            have hnot : jr ∉ S_low := (Finset.mem_sdiff.mp hjr).2
            simpa [S_low] using hnot
    have h7 : (7 : ℝ) ≤ (S_high.card : ℝ) := by exact_mod_cast hhigh_card
    have hpos : (0 : ℝ) < 1 / 2 - 11 * etaParam := by norm_num [etaParam, epsParam]
    have hmul : (7 : ℝ) * (1 / 2 - 11 * etaParam) ≤ 3 := by
      nlinarith
    norm_num [etaParam, epsParam] at hmul
  have hsame_pair : ∃ k r₁ r₂ : Fin 3, r₁ ≠ r₂ ∧
      capScore 0 k r₁ x ≤ 12 * etaParam ∧ capScore 0 k r₂ x ≤ 12 * etaParam := by
    by_contra hno
    push Not at hno
    have hinj : ∀ a ∈ S_low, ∀ b ∈ S_low, a.1 = b.1 → a = b := fun a ha b hb heq => by
      by_contra hne
      have ha' : capScore 0 a.1 a.2 x ≤ 12 * etaParam :=
        hlow_dich a.1 a.2 (Finset.mem_filter.mp ha).2
      have hb' : capScore 0 a.1 b.2 x ≤ 12 * etaParam := by
        rw [heq]
        exact hlow_dich b.1 b.2 (Finset.mem_filter.mp hb).2
      have hrne : a.2 ≠ b.2 := fun hr => hne (Prod.ext heq hr)
      exact absurd hb' (not_le.mpr (hno a.1 a.2 b.2 hrne ha'))
    have hcard_img : (S_low.image Prod.fst).card = S_low.card :=
      Finset.card_image_of_injOn fun a ha b hb h => hinj a ha b hb h
    have himg_le : (S_low.image Prod.fst).card ≤ 3 := by
      calc
        (S_low.image Prod.fst).card ≤ (Finset.univ : Finset (Fin 3)).card :=
          Finset.card_le_univ _
        _ = 3 := by simp
    have himg_eq : S_low.image Prod.fst = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp [show (S_low.image Prod.fst).card = 3 by omega])
    have hex : ∀ j : Fin 3, ∃ r : Fin 3, capScore 0 j r x ≤ 12 * etaParam := fun j => by
      have hj : j ∈ S_low.image Prod.fst := himg_eq ▸ Finset.mem_univ j
      obtain ⟨jr, hjr, hfst⟩ := Finset.mem_image.mp hj
      refine ⟨jr.2, ?_⟩
      rw [← hfst]
      exact hlow_dich jr.1 jr.2 (Finset.mem_filter.mp hjr).2
    choose r hr using hex
    have hsum_le : ∑ j : Fin 3, capScore 0 j (r j) x ≤ 36 * etaParam := by
      calc
        ∑ j : Fin 3, capScore 0 j (r j) x ≤ ∑ _j : Fin 3, (12 * etaParam) :=
          Finset.sum_le_sum fun j _ => hr j
        _ = 36 * etaParam := by rw [Fin.sum_univ_three]; ring
    have hsum_lb := row_matrix_score_lower_bound r hx
    norm_num [etaParam, epsParam] at hsum_le hsum_lb
    linarith
  obtain ⟨k, r₁, r₂, hne, hr₁, hr₂⟩ := hsame_pair
  let j : Fin 3 := k + 2
  have hpair_eq : ‖x k‖ ^ 2 + ‖x (k + 1)‖ ^ 2 = 1 - ‖x j‖ ^ 2 := by
    have h1 : ∑ i : Fin 3, ‖x i‖ ^ 2 = 1 := by rw [← norm_sq_vec3, hx, one_pow]
    rw [sum_fin3_rot (fun i => ‖x i‖ ^ 2) k] at h1
    dsimp [j]
    linarith
  have hpair_lb := sum_two_capScores_pair_lb (k := k) hne x
  let d : ℝ := Real.sqrt (1 - ‖x j‖ ^ 2)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq : d ^ 2 = 1 - ‖x j‖ ^ 2 := by
    refine Real.sq_sqrt ?_
    have h1 : ‖x j‖ ^ 2 ≤ 1 := by
      have hs := Finset.single_le_sum (fun i _ => sq_nonneg ‖x i‖) (Finset.mem_univ j)
      rw [← norm_sq_vec3, hx, one_pow] at hs
      exact hs
    linarith
  have hd_48 : d ^ 2 ≤ 48 * etaParam := by linarith
  have hd1 : d ≤ 1 / 4 := by
    have h48 : d ^ 2 ≤ (1 / 4) ^ 2 := by
      norm_num [etaParam, epsParam] at hd_48 ⊢; linarith
    have hs := Real.sqrt_le_sqrt h48
    rw [Real.sqrt_sq hd0] at hs
    norm_num at hs
    exact hs
  obtain ⟨j', r', hj'r'⟩ := axis_neighborhood_score_lb hx hd0 hd1 hd_sq
  have hd_8eta : d ≤ 8 * etaParam := by linarith [hub j' r']
  have hxj_lb : 1 - 81 * epsParam ^ 2 ≤ ‖x j‖ ^ 2 := by
    have hd_9eps : d ≤ 9 * epsParam := by
      have : 8 * etaParam = 9 * epsParam := by simp [etaParam]; ring
      linarith
    have hdsq : d ^ 2 ≤ 81 * epsParam ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 9 * epsParam by norm_num [epsParam]]
    linarith
  have havg := sum_capScore_eps_pair j x
  have havg_ub : ∑ r : Fin 3, capScore epsParam j r x ≤ 3 * tauParam := by
    calc
      ∑ r : Fin 3, capScore epsParam j r x ≤ ∑ _r : Fin 3, tauParam :=
        Finset.sum_le_sum fun r _ => hle j r
      _ = 3 * tauParam := by rw [Fin.sum_univ_three]; ring
  have havg_lb : 3 * ((1 + epsParam) * (1 - 81 * epsParam ^ 2) / 2) ≤
      ∑ r : Fin 3, capScore epsParam j r x := by
    rw [havg]
    have h1 : 0 ≤ 1 + epsParam := by norm_num [epsParam]
    have h2 : 0 ≤ (1 - epsParam) * ‖x (j + 1)‖ ^ 2 :=
      mul_nonneg (by norm_num [epsParam]) (sq_nonneg _)
    nlinarith
  norm_num [tauParam, epsParam] at havg_ub havg_lb
  linarith

/-! ## Explicit Diameter Bound & Nine-Piece Cover -/

theorem closedCap_diam_le (j r : Fin 3) :
    Metric.diam (closedCap j r) ≤ Real.sqrt (2 - 2 / 20000 ^ 2) := by
  apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
  rintro P ⟨⟨x, hx, rfl⟩, hPx⟩ Q ⟨⟨y, hy, rfl⟩, hQy⟩
  rw [projOverlap_projector] at hPx hQy
  have hc_eps : ‖capCenter epsParam j r‖ = 1 :=
    norm_capCenter (j := j) (r := r) (by norm_num [epsParam]) (by norm_num [epsParam])
  have hsum := (unit_pair_diff_and_sum_bound hx hy hc_eps).2
  have hxy_lb : (1 : ℝ) / 20000 ≤ ‖⟪x, y⟫‖ := by
    have h1 : 2 * tauParam = 1 + 1 / 20000 := by norm_num [tauParam, epsParam]
    linarith
  have hdist_sq := projector_dist_sq hx hy
  have hxy_sq : (1 / 20000 : ℝ) ^ 2 ≤ ‖⟪x, y⟫‖ ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ 1 / 20000 by norm_num]
  apply Real.le_sqrt_of_sq_le
  linarith

theorem closedCap_diam_lt_sqrt_two (j r : Fin 3) :
    Metric.diam (closedCap j r) < Real.sqrt 2 := by
  have hle := closedCap_diam_le j r
  have hlt : Real.sqrt (2 - 2 / 20000 ^ 2) < Real.sqrt 2 :=
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact hle.trans_lt hlt

/-- The 9-piece closed smaller-diameter covering of `projectorSet`. -/
theorem hasSmallCover_nine : HasSmallCover projectorSet 9 := by
  let C : Fin 9 → Set Mat3 := fun k =>
    let jr := finProdFinEquiv.symm k
    closedCap jr.1 jr.2
  refine ⟨C, ?_, ?_, ?_⟩
  · intro k P hP
    exact hP.1
  · rintro P ⟨x, hx, rfl⟩
    obtain ⟨j, r, hjr⟩ := exists_capScore_gt_tau hx
    refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (j, r), ?_⟩
    dsimp [C]
    rw [finProdFinEquiv.symm_apply_apply]
    exact (mem_closedCap_projector_iff j r hx).mpr hjr.le
  · intro k
    dsimp [C]
    rw [diam_projectorSet]
    exact closedCap_diam_lt_sqrt_two _ _

end BorsukCP2
