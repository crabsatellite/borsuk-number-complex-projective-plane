import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import BorsukCP2Model

/-!
# Hermitian Spectral Lower Bound: Eight Pieces Cannot Cover `projectorSet`

This module formalizes the lower bound ("八片不足") of `borsuk-complex-projectors.md`
purely over Mathlib, parameterized only by the classical 9-to-8 Borsuk–Ulam
statement `BorsukUlamNineEightStatement`:
1. Metric partition of unity `exists_partition_of_small_cover` on `projectorSet`
   associated to any smaller-diameter cover `HasSmallCover projectorSet m`.
2. Homogeneous lift `homLift` on `ℂ³` and uniform expectation
   `G(B) = 3 E_z[‖B^{1/2} z‖² f([B^{1/2} z])]` over `S(ℂ³) ≅ S⁵ ⊂ ℝ⁶`.
3. Hermitian positive/negative spectral splitting `H(A) = G(A⁺) - G(A⁻)` via
   Mathlib's Continuous Functional Calculus (`CFC.posPart`, `CFC.negPart`, `CFC.sqrt`),
   isolated in its own `CFCLayer` section so `Matrix.Norms.L2Operator` and
   `Matrix.Norms.Frobenius` never share a scope.
4. Identification of `3 × 3` complex Hermitian matrices with `ℝ⁹`, yielding
   `not_hasSmallCover_le_eight_of_borsukUlam`.
-/

open scoped Matrix BorsukCP2 Topology Filter Pointwise
open MeasureTheory

namespace BorsukCP2

/-- Classical Borsuk–Ulam statement `S⁸ → ℝ⁸` (no nowhere-zero continuous odd map). -/
def BorsukUlamNineEightStatement : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 8),
    ContinuousOn g {x | ‖x‖ = 1} →
    (∀ x, ‖x‖ = 1 → g (-x) = -g x) →
    ∃ x, ‖x‖ = 1 ∧ g x = 0

/-! ## Section 1: Metric Partition of Unity on `projectorSet` (Frobenius Metric) -/

section PartitionOfUnity

open scoped Matrix.Norms.Frobenius

theorem exists_partition_of_small_cover {m : ℕ} (hcov : HasSmallCover projectorSet m) :
    0 < m ∧ ∃ f : Mat3 → Fin m → ℝ,
      (∀ i, ContinuousOn (fun P => f P i) projectorSet) ∧
      (∀ P ∈ projectorSet, ∀ i, 0 ≤ f P i) ∧
      (∀ P ∈ projectorSet, ∑ i, f P i = 1) ∧
      (∀ x y : Vec3, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
        ∀ i, ¬ (0 < f (projector x) i ∧ 0 < f (projector y) i)) := by
  classical
  rcases hcov with ⟨C, hCX, hcover, hdiam⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    let u0 : Vec3 := EuclideanSpace.single 0 1
    have hu0 : ‖u0‖ = 1 := by simp [u0]
    have hmem : projector u0 ∈ projectorSet := ⟨u0, hu0, rfl⟩
    have hu := hcover hmem
    simp at hu
  refine ⟨hm_pos, ?_⟩
  let δ : Fin m → ℝ := fun i => (Real.sqrt 2 - Metric.diam (C i)) / 4
  have hδ_pos : ∀ i, 0 < δ i := fun i => by
    have hd := hdiam i
    rw [diam_projectorSet] at hd
    dsimp [δ]
    linarith
  let g : Fin m → Mat3 → ℝ := fun i P =>
    if (C i).Nonempty then max 0 (δ i - Metric.infDist P (C i)) else 0
  have hg_cont : ∀ i, Continuous (g i) := fun i => by
    dsimp [g]
    split_ifs
    · exact continuous_const.max (continuous_const.sub (Metric.continuous_infDist_pt (C i)))
    · exact continuous_const
  have hg_nonneg : ∀ i P, 0 ≤ g i P := fun i P => by
    dsimp [g]
    split_ifs <;> simp
  have hg_sum_pos : ∀ P ∈ projectorSet, 0 < ∑ i : Fin m, g i P := fun P hP => by
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcover hP)
    have hne : (C i₀).Nonempty := ⟨P, hi₀⟩
    have hinf : Metric.infDist P (C i₀) = 0 := Metric.infDist_zero_of_mem hi₀
    have hg0 : g i₀ P = δ i₀ := by
      simp [g, hne, hinf, (hδ_pos i₀).le]
    have hle := Finset.single_le_sum (fun i _ => hg_nonneg i P) (Finset.mem_univ i₀)
    linarith [hδ_pos i₀]
  let f : Mat3 → Fin m → ℝ := fun P i => g i P / ∑ k : Fin m, g k P
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hg_cont i).continuousOn.div
      (continuous_finsetSum _ fun k _ => hg_cont k).continuousOn
      fun P hP => (hg_sum_pos P hP).ne'
  · intro P hP i
    exact div_nonneg (hg_nonneg i P) (hg_sum_pos P hP).le
  · intro P hP
    dsimp [f]
    rw [← Finset.sum_div, div_self (hg_sum_pos P hP).ne']
  · intro x y hx hy hxy i ⟨hfx, hfy⟩
    have hx_mem : projector x ∈ projectorSet := ⟨x, hx, rfl⟩
    have hy_mem : projector y ∈ projectorSet := ⟨y, hy, rfl⟩
    have hsumx : 0 < ∑ k : Fin m, g k (projector x) := hg_sum_pos _ hx_mem
    have hsumy : 0 < ∑ k : Fin m, g k (projector y) := hg_sum_pos _ hy_mem
    have hgx : 0 < g i (projector x) :=
      pos_of_mul_pos_left (by simpa [f, div_eq_mul_inv] using hfx) (inv_nonneg.mpr hsumx.le)
    have hgy : 0 < g i (projector y) :=
      pos_of_mul_pos_left (by simpa [f, div_eq_mul_inv] using hfy) (inv_nonneg.mpr hsumy.le)
    have hne : (C i).Nonempty := by
      by_contra hne'
      simp [g, hne'] at hgx
    have hinf_x : Metric.infDist (projector x) (C i) < δ i := by
      simp only [g, hne, ↓reduceIte, lt_max_iff] at hgx
      rcases hgx with h0 | hlt
      · exact absurd h0 (lt_irrefl 0)
      · linarith
    have hinf_y : Metric.infDist (projector y) (C i) < δ i := by
      simp only [g, hne, ↓reduceIte, lt_max_iff] at hgy
      rcases hgy with h0 | hlt
      · exact absurd h0 (lt_irrefl 0)
      · linarith
    obtain ⟨px, hpx, hdx⟩ := (Metric.infDist_lt_iff hne).mp hinf_x
    obtain ⟨py, hpy, hdy⟩ := (Metric.infDist_lt_iff hne).mp hinf_y
    have hCb : Bornology.IsBounded (C i) := isCompact_projectorSet.isBounded.subset (hCX i)
    have hpq : dist px py ≤ Metric.diam (C i) := Metric.dist_le_diam_of_mem hCb hpx hpy
    have hdist_lt : dist (projector x) (projector y) < Real.sqrt 2 := by
      have htri : dist (projector x) (projector y) ≤
          dist (projector x) px + dist px py + dist (projector y) py := by
        calc
          dist (projector x) (projector y)
              ≤ dist (projector x) px + dist px (projector y) := dist_triangle _ _ _
          _ ≤ dist (projector x) px + (dist px py + dist py (projector y)) :=
              add_le_add le_rfl (dist_triangle _ _ _)
          _ = dist (projector x) px + dist px py + dist (projector y) py := by
              rw [dist_comm py (projector y)]; ring
      dsimp [δ] at hdx hdy
      have hd_lt : Metric.diam (C i) < Real.sqrt 2 := by
        rw [← diam_projectorSet]; exact hdiam i
      linarith
    rw [(projector_dist_eq_sqrt_two_iff hx hy).mpr hxy] at hdist_lt
    exact lt_irrefl _ hdist_lt

theorem exists_unitVec_partition_of_small_cover {m : ℕ} (hcov : HasSmallCover projectorSet m) :
    0 < m ∧ ∃ φ : Vec3 → Fin m → ℝ,
      (∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1}) ∧
      (∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i) ∧
      (∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) ∧
      (∀ {c : ℂ} (x : Vec3), ‖c‖ = 1 → ∀ i, φ (c • x) i = φ x i) ∧
      (∀ x y : Vec3, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
        ∀ i, ¬ (0 < φ x i ∧ 0 < φ y i)) := by
  obtain ⟨hm_pos, f, hf_cont, hf_nn, hf_sum, hf_orth⟩ := exists_partition_of_small_cover hcov
  refine ⟨hm_pos, fun x i => f (projector x) i, ?_, ?_, ?_, ?_, hf_orth⟩
  · intro i
    exact (hf_cont i).comp continuous_projector.continuousOn fun x hx => ⟨x, hx, rfl⟩
  · intro x hx i
    exact hf_nn _ ⟨x, hx, rfl⟩ i
  · intro x hx
    exact hf_sum _ ⟨x, hx, rfl⟩
  · intro c x hc i
    dsimp only
    rw [projector_smul_unit hc]

end PartitionOfUnity

/-! ## Section 2: Homogeneous Lift & Uniform Sphere Expectation on `S(ℂ³) ≅ S⁵` -/

/-- Homogeneous degree-2 lift `Φ_φ(w) = ‖w‖² φ(w / ‖w‖)` (`0` at `w = 0`). -/
noncomputable def homLift {m : ℕ} (φ : Vec3 → Fin m → ℝ) (w : Vec3) (i : Fin m) : ℝ :=
  if w = 0 then 0 else ‖w‖ ^ 2 * φ ((‖w‖⁻¹ : ℝ) • w) i

theorem homLift_zero {m : ℕ} (φ : Vec3 → Fin m → ℝ) (i : Fin m) :
    homLift φ 0 i = 0 := by simp [homLift]

theorem homLift_unit {m : ℕ} (φ : Vec3 → Fin m → ℝ) {w : Vec3} (hw : ‖w‖ = 1) (i : Fin m) :
    homLift φ w i = φ w i := by
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  simp [homLift, hw0, hw]

theorem homLift_nonneg {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i) (w : Vec3) (i : Fin m) :
    0 ≤ homLift φ w i := by
  by_cases hw : w = 0
  · simp [homLift, hw]
  · simp only [homLift, hw, ↓reduceIte]
    exact mul_nonneg (sq_nonneg _) (hφ_nn _ (norm_smul_inv_norm hw) i)

theorem homLift_sum {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (w : Vec3) :
    ∑ i, homLift φ w i = ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · simp [homLift, hw]
  · simp only [homLift, hw, ↓reduceIte, ← Finset.mul_sum]
    rw [hφ_sum ((‖w‖⁻¹ : ℝ) • w) (norm_smul_inv_norm hw), mul_one]

theorem homLift_le_norm_sq {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (w : Vec3) (i : Fin m) :
    homLift φ w i ≤ ‖w‖ ^ 2 := by
  calc
    homLift φ w i ≤ ∑ k, homLift φ w k :=
      Finset.single_le_sum (fun k _ => homLift_nonneg hφ_nn w k) (Finset.mem_univ i)
    _ = ‖w‖ ^ 2 := homLift_sum hφ_sum w

theorem continuous_homLift {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (i : Fin m) :
    Continuous (fun w => homLift φ w i) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  by_cases hw₀ : w₀ = 0
  · subst hw₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε), fun {w} hw => ?_⟩
    rw [dist_zero_right] at hw
    rw [homLift_zero, dist_zero_right]
    rw [Real.norm_of_nonneg (homLift_nonneg hφ_nn w i)]
    have h1 : homLift φ w i ≤ ‖w‖ ^ 2 := homLift_le_norm_sq hφ_nn hφ_sum w i
    have hw1 : ‖w‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : ‖w‖ < ε / 2 := lt_of_lt_of_le hw (min_le_right _ _)
    nlinarith [norm_nonneg w]
  · let normUnit : Vec3 → Vec3 := fun w => (‖w‖⁻¹ : ℝ) • w
    have hunit_cont : ContinuousAt normUnit w₀ :=
      (ContinuousAt.inv₀ continuous_norm.continuousAt (norm_ne_zero_iff.mpr hw₀)).smul continuousAt_id
    have hφ_at : ContinuousWithinAt (fun x => φ x i) {x : Vec3 | ‖x‖ = 1} (normUnit w₀) :=
      hφ_cont i _ (norm_smul_inv_norm hw₀)
    have hφ_comp : ContinuousAt (fun w => φ (normUnit w) i) w₀ := by
      rw [ContinuousAt]
      exact hφ_at.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hunit_cont.tendsto
          (Filter.Eventually.mono (isOpen_ne.mem_nhds hw₀) fun w hw =>
            norm_smul_inv_norm hw))
    have hmul_cont : ContinuousAt (fun w => ‖w‖ ^ 2 * φ (normUnit w) i) w₀ :=
      (ContinuousAt.pow continuous_norm.continuousAt 2).mul hφ_comp
    refine hmul_cont.congr (Filter.Eventually.mono (isOpen_ne.mem_nhds hw₀) fun w hw => ?_)
    simp [homLift, hw, normUnit]

/-! ## Section 3: Uniform Sphere Probability Measure on `S⁵ ≅ S(ℂ³)` -/

abbrev Vec6 := EuclideanSpace ℝ (Fin 3 × Fin 2)
abbrev UnitS5 := Metric.sphere (0 : Vec6) 1

noncomputable def equivReal6 : Vec3 ≃ₗᵢ[ℝ] Vec6 where
  toFun x := WithLp.toLp 2 fun p : Fin 3 × Fin 2 =>
    if p.2 = 0 then (x p.1).re else (x p.1).im
  invFun y := WithLp.toLp 2 fun i : Fin 3 =>
    ⟨y (i, 0), y (i, 1)⟩
  left_inv x := by
    ext i
    apply Complex.ext <;> simp
  right_inv y := by
    ext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp
  map_add' x y := by
    ext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp
  map_smul' r x := by
    ext p
    rcases p with ⟨i, j⟩
    fin_cases j <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      norm_sq_vec3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]

noncomputable def sphere6Prob : Measure UnitS5 :=
  ((volume : Measure Vec6).toSphere Set.univ)⁻¹ • volume.toSphere

instance sphere6Measure_neZero : NeZero ((volume : Measure Vec6).toSphere) := by
  constructor
  exact (Measure.toSphere_eq_zero_iff_finrank volume).not.mpr
    (ne_of_gt (Module.finrank_pos (R := ℝ) (M := Vec6)))

instance sphere6Prob_isProbability : IsProbabilityMeasure sphere6Prob := by
  unfold sphere6Prob
  infer_instance

noncomputable def sphere6Rotation (e : Vec6 ≃ₗᵢ[ℝ] Vec6) : UnitS5 ≃ₜ UnitS5 :=
  e.toHomeomorph.subtype fun x => by
    simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.coe_toHomeomorph, e.norm_map]

lemma sphere6Rotation_preserves_toSphere (e : Vec6 ≃ₗᵢ[ℝ] Vec6) :
    MeasurePreserving (sphere6Rotation e) volume.toSphere volume.toSphere := by
  refine ⟨(sphere6Rotation e).measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphere6Rotation e).measurable hs,
    Measure.toSphere_apply' _ ((sphere6Rotation e).measurable hs), Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (sphere6Rotation e ⁻¹' s)) =
      e ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, e u, ⟨sphere6Rotation e u, hu, rfl⟩, by simp⟩
    · rintro ⟨r, hr, v, ⟨u, hu, rfl⟩, he⟩
      refine ⟨r, hr, e.symm u, ⟨(sphere6Rotation e).symm u, ?_, rfl⟩, ?_⟩
      · simpa using hu
      · apply e.injective; simpa using he
  rw [hset]
  have he := e.measurePreserving.map_eq
  have hm := e.toMeasurableEquiv.measurableEmbedding.map_apply volume
    (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s))
  simp only [LinearIsometryEquiv.coe_toMeasurableEquiv] at hm
  rw [he] at hm
  exact hm.symm

lemma integral_sphere6_rotation (e : Vec6 ≃ₗᵢ[ℝ] Vec6) (g : UnitS5 → ℝ) :
    (∫ y, g (sphere6Rotation e y) ∂sphere6Prob) = ∫ y, g y ∂sphere6Prob :=
  ((sphere6Rotation_preserves_toSphere e).smul_measure _).integral_comp
    (sphere6Rotation e).measurableEmbedding g

lemma sphere6_coord_integrable (a b : Fin 3 × Fin 2) :
    Integrable (fun y : UnitS5 => (y : Vec6) a * (y : Vec6) b) sphere6Prob := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((PiLp.continuous_apply 2 _ a).comp continuous_subtype_val).mul
      ((PiLp.continuous_apply 2 _ b).comp continuous_subtype_val)
  · exact HasCompactSupport.of_compactSpace _

lemma sphere6_coord_cross {a b : Fin 3 × Fin 2} (hab : a ≠ b) :
    (∫ y : UnitS5, (y : Vec6) a * (y : Vec6) b ∂sphere6Prob) = 0 := by
  classical
  let e : Vec6 ≃ₗᵢ[ℝ] Vec6 := LinearIsometryEquiv.piLpCongrRight 2
    fun k => if k = a then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hi := integral_sphere6_rotation e fun y : UnitS5 => (y : Vec6) a * (y : Vec6) b
  have he : (fun y : UnitS5 => (sphere6Rotation e y : Vec6) a * (sphere6Rotation e y : Vec6) b) =
      fun y : UnitS5 => -((y : Vec6) a * (y : Vec6) b) := by
    funext y
    simp [sphere6Rotation, e, hab.symm]
  rw [he, integral_neg] at hi
  linarith

lemma sphere6_coord_diag_eq (a b : Fin 3 × Fin 2) :
    (∫ y : UnitS5, (y : Vec6) a * (y : Vec6) a ∂sphere6Prob) =
      ∫ y : UnitS5, (y : Vec6) b * (y : Vec6) b ∂sphere6Prob := by
  classical
  let e : Vec6 ≃ₗᵢ[ℝ] Vec6 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap a b)
  have hi := integral_sphere6_rotation e fun y : UnitS5 => (y : Vec6) b * (y : Vec6) b
  convert hi using 1
  congr 1
  ext y
  simp [sphere6Rotation, e, Equiv.piCongrLeft']

lemma sphere6_coord_diag (a : Fin 3 × Fin 2) :
    (∫ y : UnitS5, (y : Vec6) a * (y : Vec6) a ∂sphere6Prob) = (6 : ℝ)⁻¹ := by
  classical
  have hs : (∑ b : Fin 3 × Fin 2, ∫ y : UnitS5, (y : Vec6) b * (y : Vec6) b ∂sphere6Prob) = 1 := by
    rw [← integral_finsetSum _ fun b _ => sphere6_coord_integrable b b]
    have he : (fun y : UnitS5 => ∑ b : Fin 3 × Fin 2, (y : Vec6) b * (y : Vec6) b) =
        fun _ => (1 : ℝ) := by
      funext y
      have hn : ‖(y : Vec6)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
      have hh := EuclideanSpace.real_norm_sq_eq (y : Vec6)
      rw [hn] at hh
      simpa only [one_pow, pow_two, one_mul] using hh.symm
    rw [he]
    simp
  have hval : (6 : ℝ) * (∫ y : UnitS5, (y : Vec6) a * (y : Vec6) a ∂sphere6Prob) = 1 := by
    rw [← hs, Finset.sum_congr rfl fun b _ => sphere6_coord_diag_eq b a]
    simp
  exact eq_inv_of_mul_eq_one_right hval

theorem sphere6_complex_quadratic_integral (Q : Mat3) (_hQ : Q.IsHermitian) :
    3 * ∫ y : UnitS5,
      (⟪equivReal6.symm (y : Vec6), WithLp.toLp 2 (Q *ᵥ (equivReal6.symm (y : Vec6)).ofLp)⟫).re
      ∂sphere6Prob = (Q.trace).re := by
  let g : Fin 3 → Fin 3 → UnitS5 → ℝ := fun i j y =>
    (Q i j).re * ((y : Vec6) (i, 0) * (y : Vec6) (j, 0) + (y : Vec6) (i, 1) * (y : Vec6) (j, 1)) +
    (Q i j).im * ((y : Vec6) (i, 1) * (y : Vec6) (j, 0) - (y : Vec6) (i, 0) * (y : Vec6) (j, 1))
  have hg_eq : (fun y : UnitS5 =>
      (⟪equivReal6.symm (y : Vec6), WithLp.toLp 2 (Q *ᵥ (equivReal6.symm (y : Vec6)).ofLp)⟫).re) =
      fun y : UnitS5 => ∑ i : Fin 3, ∑ j : Fin 3, g i j y := by
    funext y
    rw [inner_vec3_eq, Complex.re_sum]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hz : ∀ k : Fin 3,
        (equivReal6.symm (y : Vec6) k) = ⟨(y : Vec6) (k, 0), (y : Vec6) (k, 1)⟩ := fun k => rfl
    dsimp [g]
    rw [hz i, hz j]
    simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hg_int : ∀ i j : Fin 3, Integrable (g i j) sphere6Prob := fun i j => by
    dsimp [g]
    exact (((sphere6_coord_integrable (i, 0) (j, 0)).add
      (sphere6_coord_integrable (i, 1) (j, 1))).const_mul _).add
      (((sphere6_coord_integrable (i, 1) (j, 0)).sub
      (sphere6_coord_integrable (i, 0) (j, 1))).const_mul _)
  rw [hg_eq, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hg_int i j]
  simp_rw [integral_finsetSum _ fun j _ => hg_int _ j]
  have hterm_int : ∀ i j : Fin 3,
      ∫ y : UnitS5, g i j y ∂sphere6Prob = if i = j then (Q i i).re / 3 else 0 := fun i j => by
    let t1 : UnitS5 → ℝ := fun y =>
      (Q i j).re * ((y : Vec6) (i, 0) * (y : Vec6) (j, 0) + (y : Vec6) (i, 1) * (y : Vec6) (j, 1))
    let t2 : UnitS5 → ℝ := fun y =>
      (Q i j).im * ((y : Vec6) (i, 1) * (y : Vec6) (j, 0) - (y : Vec6) (i, 0) * (y : Vec6) (j, 1))
    have ht1 : Integrable t1 sphere6Prob :=
      ((sphere6_coord_integrable (i, 0) (j, 0)).add
        (sphere6_coord_integrable (i, 1) (j, 1))).const_mul _
    have ht2 : Integrable t2 sphere6Prob :=
      ((sphere6_coord_integrable (i, 1) (j, 0)).sub
        (sphere6_coord_integrable (i, 0) (j, 1))).const_mul _
    change ∫ y : UnitS5, t1 y + t2 y ∂sphere6Prob = if i = j then (Q i i).re / 3 else 0
    rw [integral_add ht1 ht2]
    simp only [t1, t2, integral_const_mul]
    rw [integral_add (sphere6_coord_integrable (i, 0) (j, 0)) (sphere6_coord_integrable (i, 1) (j, 1)),
      integral_sub (sphere6_coord_integrable (i, 1) (j, 0)) (sphere6_coord_integrable (i, 0) (j, 1))]
    by_cases hij : i = j
    · subst hij
      have hc1 : (∫ y : UnitS5, (y : Vec6) (i, 0) * (y : Vec6) (i, 1) ∂sphere6Prob) = 0 :=
        sphere6_coord_cross (by simp)
      have hc2 : (∫ y : UnitS5, (y : Vec6) (i, 1) * (y : Vec6) (i, 0) ∂sphere6Prob) = 0 :=
        sphere6_coord_cross (by simp)
      simp only [↓reduceIte, sphere6_coord_diag (i, 0), sphere6_coord_diag (i, 1), hc1, hc2]
      ring
    · have h00 : (i, (0 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
      have h11 : (i, (1 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
      have h01 : (i, (0 : Fin 2)) ≠ (j, 1) := fun h => hij (congrArg Prod.fst h)
      have h10 : (i, (1 : Fin 2)) ≠ (j, 0) := fun h => hij (congrArg Prod.fst h)
      simp only [hij, ↓reduceIte, sphere6_coord_cross h00, sphere6_coord_cross h11,
        sphere6_coord_cross h01, sphere6_coord_cross h10]
      ring
  simp_rw [hterm_int]
  have hsum : (∑ i : Fin 3, ∑ j : Fin 3, if i = j then (Q i i).re / 3 else 0) =
      (Q.trace).re / 3 := by
    simp [Matrix.trace, Complex.re_sum, Finset.sum_div]
  rw [hsum]
  ring

/-- Linear bijection from `ℝ⁹` onto `3 × 3` complex Hermitian matrices. -/
noncomputable def hermCoords9 (x : EuclideanSpace ℝ (Fin 9)) : Mat3 :=
  fun i j =>
    match i, j with
    | 0, 0 => (x 0 : ℂ)
    | 1, 1 => (x 1 : ℂ)
    | 2, 2 => (x 2 : ℂ)
    | 0, 1 => (x 3 : ℂ) + (x 4 : ℂ) * Complex.I
    | 1, 0 => (x 3 : ℂ) - (x 4 : ℂ) * Complex.I
    | 0, 2 => (x 5 : ℂ) + (x 6 : ℂ) * Complex.I
    | 2, 0 => (x 5 : ℂ) - (x 6 : ℂ) * Complex.I
    | 1, 2 => (x 7 : ℂ) + (x 8 : ℂ) * Complex.I
    | 2, 1 => (x 7 : ℂ) - (x 8 : ℂ) * Complex.I

theorem hermCoords9_isHermitian (x : EuclideanSpace ℝ (Fin 9)) :
    (hermCoords9 x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [hermCoords9]; try ring)

theorem hermCoords9_neg (x : EuclideanSpace ℝ (Fin 9)) :
    hermCoords9 (-x) = -hermCoords9 x := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [hermCoords9]; try ring)

theorem hermCoords9_eq_zero_iff (x : EuclideanSpace ℝ (Fin 9)) :
    hermCoords9 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext k
    fin_cases k
    · simpa [hermCoords9] using congrArg Complex.re (congrFun (congrFun h 0) 0)
    · simpa [hermCoords9] using congrArg Complex.re (congrFun (congrFun h 1) 1)
    · simpa [hermCoords9] using congrArg Complex.re (congrFun (congrFun h 2) 2)
    · simpa [hermCoords9] using congrArg Complex.re (congrFun (congrFun h 0) 1)
    · simpa [hermCoords9] using congrArg Complex.im (congrFun (congrFun h 0) 1)
    · simpa [hermCoords9] using congrArg Complex.re (congrFun (congrFun h 0) 2)
    · simpa [hermCoords9] using congrArg Complex.im (congrFun (congrFun h 0) 2)
    · simpa [hermCoords9] using congrArg Complex.re (congrFun (congrFun h 1) 2)
    · simpa [hermCoords9] using congrArg Complex.im (congrFun (congrFun h 1) 2)
  · rintro rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hermCoords9]

/-! ## Section 4: Isolated CFC Spectral Layer (`MatrixOrder` + `L2Operator`) -/

section CFCLayer

open scoped MatrixOrder Matrix.Norms.L2Operator

local notation "op" => Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)

lemma continuous_hermCoords9_l2 : Continuous hermCoords9 := by
  let L : EuclideanSpace ℝ (Fin 9) →ₗ[ℝ] Mat3 :=
    { toFun := hermCoords9
      map_add' := fun x y => by
        ext i j
        fin_cases i <;> fin_cases j <;> (simp [hermCoords9]; try ring)
      map_smul' := fun r x => by
        ext i j
        fin_cases i <;> fin_cases j <;> (simp [hermCoords9]; try ring) }
  exact L.continuous_of_finiteDimensional

lemma matrix_op_action_norm_sq (S : Mat3) (v : Vec3) :
    ‖op S v‖ ^ 2 = (⟪v, op (Sᴴ * S) v⟫).re := by
  have h1 : ((‖op S v‖ ^ 2 : ℝ) : ℂ) = ⟪op S v, op S v⟫ := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : ⟪op S v, op S v⟫ = ⟪v, op (Sᴴ * S) v⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose]
    change ⟪v, (op Sᴴ * op S) v⟫ = ⟪v, op (Sᴴ * S) v⟫
    rw [← map_mul]
  rw [h2] at h1
  have hre := congrArg Complex.re h1
  simpa [-Complex.ofReal_pow] using hre

lemma matrix_sqrt_action_norm_sq {Q : Mat3} (hQ : 0 ≤ Q) (v : Vec3) :
    ‖op (CFC.sqrt Q) v‖ ^ 2 = (⟪v, op Q v⟫).re := by
  rw [matrix_op_action_norm_sq (CFC.sqrt Q) v]
  have hS_star : (CFC.sqrt Q)ᴴ = CFC.sqrt Q :=
    (by simpa using (CFC.sqrt_nonneg Q).1 : (CFC.sqrt Q).IsHermitian).eq
  rw [hS_star, CFC.sqrt_mul_sqrt_self Q hQ]

lemma matrix_sqrt_kernel {Q : Mat3} (hQ : 0 ≤ Q) {v : Vec3} (hv : op Q v = 0) :
    op (CFC.sqrt Q) v = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [matrix_sqrt_action_norm_sq hQ v, hv, inner_zero_right, Complex.zero_re]

lemma matrix_sqrt_mul_zero_of_mul_zero {B₁ B₂ : Mat3} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h12 : B₁ * B₂ = 0) : CFC.sqrt B₂ * CFC.sqrt B₁ = 0 := by
  let S₁ := CFC.sqrt B₁
  let S₂ := CFC.sqrt B₂
  have hS₁H : S₁ᴴ = S₁ :=
    (by simpa using (CFC.sqrt_nonneg B₁).1 : S₁.IsHermitian).eq
  have hB₂H : B₂ᴴ = B₂ :=
    (by simpa using hB₂.1 : B₂.IsHermitian).eq
  have hS₁B₂ : S₁ * B₂ = 0 := by
    ext i j
    let v : Vec3 := WithLp.toLp 2 fun k => B₂ k j
    have hv : op B₁ v = 0 := by
      ext k
      simpa [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
        congrFun (congrFun h12 k) j
    have hSv := matrix_sqrt_kernel hB₁ hv
    simpa [S₁, v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrArg (fun w : Vec3 => w.ofLp i) hSv
  have hB₂S₁ : B₂ * S₁ = 0 := by
    have hstar : (S₁ * B₂)ᴴ = 0 := by rw [hS₁B₂, Matrix.conjTranspose_zero]
    rwa [Matrix.conjTranspose_mul, hS₁H, hB₂H] at hstar
  ext i j
  let v : Vec3 := WithLp.toLp 2 fun k => S₁ k j
  have hv : op B₂ v = 0 := by
    ext k
    simpa [v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
      congrFun (congrFun hB₂S₁ k) j
  have hSv := matrix_sqrt_kernel hB₂ hv
  simpa [S₂, v, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply] using
    congrArg (fun w : Vec3 => w.ofLp i) hSv

lemma matrix_sqrt_images_orthogonal {B₁ B₂ : Mat3} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (h12 : B₁ * B₂ = 0) (v₁ v₂ : Vec3) :
    ⟪op (CFC.sqrt B₁) v₁, op (CFC.sqrt B₂) v₂⟫ = 0 := by
  have h21 : CFC.sqrt B₂ * CFC.sqrt B₁ = 0 := matrix_sqrt_mul_zero_of_mul_zero hB₁ hB₂ h12
  have h12' : CFC.sqrt B₁ * CFC.sqrt B₂ = 0 := by
    have hstar : (CFC.sqrt B₂ * CFC.sqrt B₁)ᴴ = 0 := by rw [h21, Matrix.conjTranspose_zero]
    have h1H : (CFC.sqrt B₁)ᴴ = CFC.sqrt B₁ :=
      (by simpa using (CFC.sqrt_nonneg B₁).1 : (CFC.sqrt B₁).IsHermitian).eq
    have h2H : (CFC.sqrt B₂)ᴴ = CFC.sqrt B₂ :=
      (by simpa using (CFC.sqrt_nonneg B₂).1 : (CFC.sqrt B₂).IsHermitian).eq
    rwa [Matrix.conjTranspose_mul, h1H, h2H] at hstar
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star,
    (Matrix.isHermitian_iff_isSelfAdjoint.mp
      (by simpa using (CFC.sqrt_nonneg B₁).1 : (CFC.sqrt B₁).IsHermitian)).star_eq]
  change ⟪v₁, (op (CFC.sqrt B₁) * op (CFC.sqrt B₂)) v₂⟫ = 0
  rw [← map_mul, h12', map_zero]
  simp

lemma matrix_l2_opNorm_sqrt_sq {Q : Mat3} (hQ : 0 ≤ Q) :
    ‖CFC.sqrt Q‖ ^ 2 = ‖Q‖ := by
  have h1 : ‖(CFC.sqrt Q)ᴴ * CFC.sqrt Q‖ = ‖CFC.sqrt Q‖ * ‖CFC.sqrt Q‖ :=
    Matrix.l2_opNorm_conjTranspose_mul_self (CFC.sqrt Q)
  have hSH : (CFC.sqrt Q)ᴴ = CFC.sqrt Q :=
    (by simpa using (CFC.sqrt_nonneg Q).1 : (CFC.sqrt Q).IsHermitian).eq
  rw [hSH, CFC.sqrt_mul_sqrt_self Q hQ] at h1
  linarith [pow_two ‖CFC.sqrt Q‖]

/-- Positive-semidefinite extension `G(B) = 3 E_z[Φ_φ(B^{1/2} z)]`. -/
noncomputable def posExtension {m : ℕ} (φ : Vec3 → Fin m → ℝ) (Q : Mat3) (i : Fin m) : ℝ :=
  3 * ∫ y : UnitS5, homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i ∂sphere6Prob

lemma posExtension_nonneg {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i) (Q : Mat3) (i : Fin m) :
    0 ≤ posExtension φ Q i := by
  apply mul_nonneg (by norm_num)
  exact integral_nonneg fun y => homLift_nonneg hφ_nn _ i

lemma posExtension_integrable {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (Q : Mat3) (i : Fin m) :
    Integrable (fun y : UnitS5 => homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i)
      sphere6Prob := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact (continuous_homLift hφ_cont hφ_nn hφ_sum i).comp
      ((op (CFC.sqrt Q)).continuous.comp (equivReal6.symm.continuous.comp continuous_subtype_val))
  · exact HasCompactSupport.of_compactSpace _

lemma posExtension_sum {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1)
    {Q : Mat3} (hQ : 0 ≤ Q) :
    ∑ i, posExtension φ Q i = (Q.trace).re := by
  unfold posExtension
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ =>
    posExtension_integrable hφ_cont hφ_nn hφ_sum Q i]
  have hfun : (fun y : UnitS5 =>
      ∑ i, homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i) =
      fun y : UnitS5 =>
        (⟪equivReal6.symm (y : Vec6),
          WithLp.toLp 2 (Q *ᵥ (equivReal6.symm (y : Vec6)).ofLp)⟫).re := by
    funext y
    rw [homLift_sum hφ_sum, matrix_sqrt_action_norm_sq hQ]
    rfl
  rw [hfun]
  exact sphere6_complex_quadratic_integral Q (by simpa using hQ.1)

lemma continuous_op_apply (v : Vec3) : Continuous (fun S : Mat3 => op S v) := by
  rw [Metric.continuous_iff]
  intro S₀ ε hε
  refine ⟨ε / (‖v‖ + 1), div_pos hε (by positivity), fun S hS => ?_⟩
  rw [dist_eq_norm] at hS ⊢
  have hsub : op S v - op S₀ v = op (S - S₀) v := by
    rw [map_sub]
    rfl
  rw [hsub]
  have hle : ‖op (S - S₀) v‖ ≤ ‖S - S₀‖ * ‖v‖ := by
    have h := (op (S - S₀)).le_opNorm v
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at h
  have hbound : ‖S - S₀‖ * ‖v‖ ≤ ‖S - S₀‖ * (‖v‖ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hlt : ‖S - S₀‖ * (‖v‖ + 1) < ε :=
    (lt_div_iff₀ (by positivity : (0 : ℝ) < ‖v‖ + 1)).mp hS
  exact lt_of_le_of_lt (hle.trans hbound) hlt

private lemma matrix_sqrt_continuousOn :
    ContinuousOn (CFC.sqrt : Mat3 → Mat3) {Q : Mat3 | 0 ≤ Q} :=
  CFC.continuousOn_sqrt

private lemma posExtension_integrand_continuousWithinAt {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (i : Fin m)
    {Q₀ : Mat3} (hQ₀ : 0 ≤ Q₀) (y : UnitS5) :
    ContinuousWithinAt
      (fun Q => homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i)
      {Q : Mat3 | 0 ≤ Q} Q₀ := by
  have hc1 : ContinuousWithinAt (CFC.sqrt : Mat3 → Mat3) {Q : Mat3 | 0 ≤ Q} Q₀ :=
    matrix_sqrt_continuousOn Q₀ hQ₀
  have hcomp : Continuous (fun S : Mat3 => homLift φ (op S (equivReal6.symm (y : Vec6))) i) :=
    (continuous_homLift hφ_cont hφ_nn hφ_sum i).comp
      (continuous_op_apply (equivReal6.symm (y : Vec6)))
  exact hcomp.continuousAt.comp_continuousWithinAt hc1

private lemma posExtension_integrand_bound {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (i : Fin m)
    {Q₀ Q : Mat3} (hQdist : dist Q Q₀ < 1) (hQs : 0 ≤ Q) (y : UnitS5) :
    ‖homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i‖ ≤ ‖Q₀‖ + 1 := by
  have hnn : 0 ≤ homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i :=
    homLift_nonneg hφ_nn _ i
  rw [Real.norm_of_nonneg hnn]
  have h1 : homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i ≤
      ‖op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))‖ ^ 2 :=
    homLift_le_norm_sq hφ_nn hφ_sum _ i
  have hy_norm : ‖equivReal6.symm (y : Vec6)‖ = 1 := by
    rw [equivReal6.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp y.property
  have h2 : ‖op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))‖ ≤ ‖CFC.sqrt Q‖ := by
    have hle := (op (CFC.sqrt Q)).le_opNorm (equivReal6.symm (y : Vec6))
    rwa [Matrix.l2_opNorm_toEuclideanCLM, hy_norm, mul_one] at hle
  have h3 : ‖op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))‖ ^ 2 ≤ ‖CFC.sqrt Q‖ ^ 2 := by
    nlinarith [norm_nonneg (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))), norm_nonneg (CFC.sqrt Q)]
  have h4 : ‖Q‖ ≤ ‖Q₀‖ + 1 := by
    have htri : ‖Q‖ ≤ ‖Q - Q₀‖ + ‖Q₀‖ := by
      calc
        ‖Q‖ = ‖(Q - Q₀) + Q₀‖ := by simp
        _ ≤ ‖Q - Q₀‖ + ‖Q₀‖ := norm_add_le _ _
    rw [← dist_eq_norm] at htri
    linarith
  rw [matrix_l2_opNorm_sqrt_sq hQs] at h3
  exact h1.trans (h3.trans h4)

lemma posExtension_continuousOn {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (i : Fin m) :
    ContinuousOn (fun Q => posExtension φ Q i) {Q : Mat3 | 0 ≤ Q} := by
  unfold posExtension
  intro Q₀ hQ₀
  have hmeas : ∀ᶠ Q in 𝓝[{Q : Mat3 | 0 ≤ Q}] Q₀,
      AEStronglyMeasurable
        (fun y : UnitS5 => homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i)
        sphere6Prob :=
    Filter.Eventually.of_forall fun Q =>
      (posExtension_integrable hφ_cont hφ_nn hφ_sum Q i).aestronglyMeasurable
  have hbound : ∀ᶠ Q in 𝓝[{Q : Mat3 | 0 ≤ Q}] Q₀,
      ∀ᵐ (y : UnitS5) ∂sphere6Prob,
        ‖homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i‖ ≤ ‖Q₀‖ + 1 := by
    have hnb : {Q : Mat3 | dist Q Q₀ < 1} ∈ 𝓝 Q₀ := Metric.ball_mem_nhds Q₀ zero_lt_one
    refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.mono hnb fun Q hQdist hQs => ?_)
    exact ae_of_all sphere6Prob fun y : UnitS5 =>
      posExtension_integrand_bound hφ_nn hφ_sum i hQdist hQs y
  have hcont_y : ∀ y : UnitS5, ContinuousWithinAt
      (fun Q => homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i)
      {Q : Mat3 | 0 ≤ Q} Q₀ :=
    fun y => posExtension_integrand_continuousWithinAt hφ_cont hφ_nn hφ_sum i hQ₀ y
  have hc_int : ContinuousWithinAt
      (fun Q => ∫ y : UnitS5, homLift φ (op (CFC.sqrt Q) (equivReal6.symm (y : Vec6))) i ∂sphere6Prob)
      {Q : Mat3 | 0 ≤ Q} Q₀ :=
    continuousWithinAt_of_dominated hmeas hbound (integrable_const (‖Q₀‖ + 1))
      (Filter.Eventually.of_forall hcont_y)
  exact continuousWithinAt_const.mul hc_int

lemma posExtension_orthogonal {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_orth : ∀ x y : Vec3, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
      ∀ i, ¬ (0 < φ x i ∧ 0 < φ y i))
    {B₁ B₂ : Mat3} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (h12 : B₁ * B₂ = 0) (i : Fin m) :
    posExtension φ B₁ i * posExtension φ B₂ i = 0 := by
  by_contra hmul
  have hp1 : posExtension φ B₁ i ≠ 0 := (mul_ne_zero_iff.mp hmul).1
  have hp2 : posExtension φ B₂ i ≠ 0 := (mul_ne_zero_iff.mp hmul).2
  have hex : ∀ {B : Mat3}, posExtension φ B i ≠ 0 →
      ∃ y : UnitS5, 0 < homLift φ (op (CFC.sqrt B) (equivReal6.symm (y : Vec6))) i := by
    intro B hB
    by_contra hnone
    push Not at hnone
    have hzero_fun : (fun y : UnitS5 =>
        homLift φ (op (CFC.sqrt B) (equivReal6.symm (y : Vec6))) i) = 0 := by
      funext y
      exact le_antisymm (hnone y) (homLift_nonneg hφ_nn _ i)
    apply hB
    simp [posExtension, hzero_fun]
  obtain ⟨y₁, hy₁⟩ := hex hp1
  obtain ⟨y₂, hy₂⟩ := hex hp2
  let w₁ : Vec3 := op (CFC.sqrt B₁) (equivReal6.symm (y₁ : Vec6))
  let w₂ : Vec3 := op (CFC.sqrt B₂) (equivReal6.symm (y₂ : Vec6))
  change 0 < homLift φ w₁ i at hy₁
  change 0 < homLift φ w₂ i at hy₂
  have hw₁_ne : w₁ ≠ 0 := fun h => by
    rw [h, homLift_zero] at hy₁; exact lt_irrefl 0 hy₁
  have hw₂_ne : w₂ ≠ 0 := fun h => by
    rw [h, homLift_zero] at hy₂; exact lt_irrefl 0 hy₂
  let u₁ : Vec3 := (‖w₁‖⁻¹ : ℝ) • w₁
  let u₂ : Vec3 := (‖w₂‖⁻¹ : ℝ) • w₂
  have hu₁ : ‖u₁‖ = 1 := norm_smul_inv_norm hw₁_ne
  have hu₂ : ‖u₂‖ = 1 := norm_smul_inv_norm hw₂_ne
  have horth_u : ⟪u₁, u₂⟫ = 0 := by
    have hw_orth : ⟪w₁, w₂⟫ = 0 := matrix_sqrt_images_orthogonal hB₁ hB₂ h12 _ _
    simp [u₁, u₂, hw_orth]
  have hφu₁ : 0 < φ u₁ i := by
    have hnorm_pos : 0 < ‖w₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₁_ne)
    have h1 : 0 < ‖w₁‖ ^ 2 * φ u₁ i := by
      simpa [homLift, hw₁_ne, u₁] using hy₁
    exact pos_of_mul_pos_right h1 hnorm_pos.le
  have hφu₂ : 0 < φ u₂ i := by
    have hnorm_pos : 0 < ‖w₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw₂_ne)
    have h2 : 0 < ‖w₂‖ ^ 2 * φ u₂ i := by
      simpa [homLift, hw₂_ne, u₂] using hy₂
    exact pos_of_mul_pos_right h2 hnorm_pos.le
  exact hφ_orth u₁ u₂ hu₁ hu₂ horth_u i ⟨hφu₁, hφu₂⟩

/-- Signed spectral extension `H(A) = G(A⁺) - G(A⁻)` on Hermitian matrices. -/
noncomputable def signedExtension {m : ℕ} (φ : Vec3 → Fin m → ℝ) (A : Mat3) (i : Fin m) : ℝ :=
  posExtension φ A⁺ i - posExtension φ A⁻ i

lemma signedExtension_odd {m : ℕ} (φ : Vec3 → Fin m → ℝ) (A : Mat3) :
    signedExtension φ (-A) = -signedExtension φ A := by
  ext i
  simp [signedExtension, CFC.posPart_neg, CFC.negPart_neg]

lemma signedExtension_continuous_hermCoords9 {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1) (i : Fin m) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 9) => signedExtension φ (hermCoords9 x) i) := by
  have hpos : ContinuousOn (fun A : Mat3 => A⁺) {A : Mat3 | IsSelfAdjoint A} := by
    have hc : Continuous (fun A : Mat3 => (1 / 2 : ℝ) • (CFC.abs A + A)) :=
      (continuous_const : Continuous fun _ : Mat3 => (1 / 2 : ℝ)).smul
        (CFC.continuous_abs.add continuous_id)
    apply hc.continuousOn.congr
    intro A hA
    change A⁺ = (1 / 2 : ℝ) • (CFC.abs A + A)
    rw [CFC.abs_add_self A hA, two_smul, smul_add]
    module
  have hneg : ContinuousOn (fun A : Mat3 => A⁻) {A : Mat3 | IsSelfAdjoint A} := by
    have hc : Continuous (fun A : Mat3 => (1 / 2 : ℝ) • (CFC.abs A - A)) :=
      (continuous_const : Continuous fun _ : Mat3 => (1 / 2 : ℝ)).smul
        (CFC.continuous_abs.sub continuous_id)
    apply hc.continuousOn.congr
    intro A hA
    change A⁻ = (1 / 2 : ℝ) • (CFC.abs A - A)
    rw [CFC.abs_sub_self A hA, two_smul, smul_add]
    module
  have hH_cont : ContinuousOn (fun A => signedExtension φ A i) {A : Mat3 | IsSelfAdjoint A} :=
    ((posExtension_continuousOn hφ_cont hφ_nn hφ_sum i).comp hpos
      fun A _ => CFC.posPart_nonneg A).sub
      ((posExtension_continuousOn hφ_cont hφ_nn hφ_sum i).comp hneg
        fun A _ => CFC.negPart_nonneg A)
  rw [continuous_iff_continuousAt]
  intro x
  exact ((hH_cont _ (hermCoords9_isHermitian x)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_hermCoords9_l2.continuousAt.tendsto
      (Filter.Eventually.of_forall hermCoords9_isHermitian)))

lemma posSemidef_trace_re_eq_zero_iff {Q : Mat3} (hQ : 0 ≤ Q) :
    (Q.trace).re = 0 ↔ Q = 0 := by
  constructor
  · intro htr
    let S := CFC.sqrt Q
    have hSS : Sᴴ * S = Q := by
      have hSH : Sᴴ = S :=
        (by simpa using (CFC.sqrt_nonneg Q).1 : S.IsHermitian).eq
      rw [hSH]
      exact CFC.sqrt_mul_sqrt_self Q hQ
    have hsum : ((Sᴴ * S).trace).re = ∑ i : Fin 3, ∑ j : Fin 3, ‖S i j‖ ^ 2 := by
      have h : (Sᴴ * S).trace = ∑ i : Fin 3, ∑ j : Fin 3, ((‖S i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        exact complex_star_mul_self (S j i)
      rw [h, Complex.re_sum]
      simp only [Complex.re_sum, Complex.ofReal_re]
    rw [hSS, htr] at hsum
    have hS0 : S = 0 := by
      ext i j
      have h1 : ∑ k : Fin 3, ‖S i k‖ ^ 2 = 0 := by
        have hle := Finset.sum_eq_zero_iff_of_nonneg (fun i' _ =>
          Finset.sum_nonneg fun j' _ => sq_nonneg ‖S i' j'‖) |>.mp hsum.symm
        exact hle i (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖S i k‖).mp h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j)))
    rw [← hSS, hS0, Matrix.mul_zero]
  · rintro rfl
    simp

lemma signedExtension_abs_sum {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1)
    (hφ_orth : ∀ x y : Vec3, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
      ∀ i, ¬ (0 < φ x i ∧ 0 < φ y i))
    {A : Mat3} (_hA : IsSelfAdjoint A) :
    ∑ i, |signedExtension φ A i| = (A⁺.trace).re + (A⁻.trace).re := by
  have hcoord : ∀ i : Fin m,
      |signedExtension φ A i| = posExtension φ A⁺ i + posExtension φ A⁻ i := fun i => by
    have hp := posExtension_nonneg hφ_nn A⁺ i
    have hn := posExtension_nonneg hφ_nn A⁻ i
    have hprod := posExtension_orthogonal hφ_nn hφ_orth
      (CFC.posPart_nonneg A) (CFC.negPart_nonneg A) (CFC.posPart_mul_negPart A) i
    rcases mul_eq_zero.mp hprod with hz | hz
    · simp [signedExtension, hz, abs_of_nonneg hn]
    · simp [signedExtension, hz, abs_of_nonneg hp]
  simp_rw [hcoord, Finset.sum_add_distrib,
    posExtension_sum hφ_cont hφ_nn hφ_sum (CFC.posPart_nonneg A),
    posExtension_sum hφ_cont hφ_nn hφ_sum (CFC.negPart_nonneg A)]

/-- Pure-Mathlib bridge from a unit-sphere orthogonal partition of unity to a continuous
odd nowhere-zero map `ℝ⁹ → ℝᵐ`. -/
theorem exists_odd_nowhere_zero_of_unitVec_partition {m : ℕ} {φ : Vec3 → Fin m → ℝ}
    (hφ_cont : ∀ i, ContinuousOn (fun x => φ x i) {x : Vec3 | ‖x‖ = 1})
    (hφ_nn : ∀ x : Vec3, ‖x‖ = 1 → ∀ i, 0 ≤ φ x i)
    (hφ_sum : ∀ x : Vec3, ‖x‖ = 1 → ∑ i, φ x i = 1)
    (hφ_orth : ∀ x y : Vec3, ‖x‖ = 1 → ‖y‖ = 1 → ⟪x, y⟫ = 0 →
      ∀ i, ¬ (0 < φ x i ∧ 0 < φ y i)) :
    ∃ G : EuclideanSpace ℝ (Fin 9) → (Fin m → ℝ),
      Continuous G ∧
      (∀ x, G (-x) = -G x) ∧
      (∀ x, x ≠ 0 → G x ≠ 0) := by
  refine ⟨fun x => signedExtension φ (hermCoords9 x), ?_, ?_, ?_⟩
  · exact continuous_pi fun i => signedExtension_continuous_hermCoords9 hφ_cont hφ_nn hφ_sum i
  · intro x
    dsimp only
    rw [hermCoords9_neg, signedExtension_odd]
  · intro x hx hG0
    have hA : (hermCoords9 x).IsHermitian := hermCoords9_isHermitian x
    have hA' : IsSelfAdjoint (hermCoords9 x) := hA
    have hAx_ne : hermCoords9 x ≠ 0 := fun h => hx ((hermCoords9_eq_zero_iff x).mp h)
    have hpos_sum : 0 < ((hermCoords9 x)⁺.trace).re + ((hermCoords9 x)⁻.trace).re := by
      have hp_nn : 0 ≤ ((hermCoords9 x)⁺.trace).re := by
        rw [← posExtension_sum hφ_cont hφ_nn hφ_sum (CFC.posPart_nonneg (hermCoords9 x))]
        exact Finset.sum_nonneg fun i _ => posExtension_nonneg hφ_nn _ i
      have hn_nn : 0 ≤ ((hermCoords9 x)⁻.trace).re := by
        rw [← posExtension_sum hφ_cont hφ_nn hφ_sum (CFC.negPart_nonneg (hermCoords9 x))]
        exact Finset.sum_nonneg fun i _ => posExtension_nonneg hφ_nn _ i
      have hne_both : (hermCoords9 x)⁺ ≠ 0 ∨ (hermCoords9 x)⁻ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hAx_ne
        rw [← CFC.posPart_sub_negPart (hermCoords9 x) hA', hboth.1, hboth.2, sub_zero]
      rcases hne_both with hp0 | hn0
      · have hp_pos : 0 < ((hermCoords9 x)⁺.trace).re := lt_of_le_of_ne hp_nn fun h =>
          hp0 ((posSemidef_trace_re_eq_zero_iff (CFC.posPart_nonneg (hermCoords9 x))).mp h.symm)
        linarith
      · have hn_pos : 0 < ((hermCoords9 x)⁻.trace).re := lt_of_le_of_ne hn_nn fun h =>
          hn0 ((posSemidef_trace_re_eq_zero_iff (CFC.negPart_nonneg (hermCoords9 x))).mp h.symm)
        linarith
    have hzero_sum : ∑ i, |signedExtension φ (hermCoords9 x) i| = 0 := by
      simp [hG0]
    rw [signedExtension_abs_sum hφ_cont hφ_nn hφ_sum hφ_orth hA'] at hzero_sum
    linarith

end CFCLayer

/-! ## Section 5: 9-Dimensional Hermitian Coordinate Identification & Lower Bound -/

section Reduction

open scoped Matrix.Norms.Frobenius

/-- Conditional on `BorsukUlamNineEightStatement`, no `m ≤ 8` smaller-diameter sets cover `projectorSet`. -/
theorem not_hasSmallCover_le_eight_of_borsukUlam (hBU : BorsukUlamNineEightStatement)
    {m : ℕ} (hm : m ≤ 8) : ¬ HasSmallCover projectorSet m := by
  intro hcov
  obtain ⟨_, φ, hφ_cont, hφ_nn, hφ_sum, _, hφ_orth⟩ :=
    exists_unitVec_partition_of_small_cover hcov
  obtain ⟨G, hG_cont, hG_odd, hG_nz⟩ :=
    exists_odd_nowhere_zero_of_unitVec_partition hφ_cont hφ_nn hφ_sum hφ_orth
  let g : EuclideanSpace ℝ (Fin 9) → EuclideanSpace ℝ (Fin 8) := fun x =>
    WithLp.toLp 2 fun k : Fin 8 =>
      if hk : (k : ℕ) < m then G x ⟨k, hk⟩ else 0
  have hg_cont : Continuous g := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro k
    by_cases hk : (k : ℕ) < m
    · simp only [hk, ↓reduceDIte]
      exact (continuous_apply ⟨k, hk⟩).comp hG_cont
    · simp only [hk, ↓reduceDIte]
      exact continuous_const
  have hg_odd : ∀ x, ‖x‖ = 1 → g (-x) = -g x := fun x _ => by
    ext k
    by_cases hk : (k : ℕ) < m
    · simp [g, hk, hG_odd]
    · simp [g, hk]
  obtain ⟨x, hx_norm, hgx⟩ := hBU g hg_cont.continuousOn hg_odd
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; norm_num)
  apply hG_nz x hx_ne
  ext ⟨i, hi⟩
  have hk_lt : i < 8 := lt_of_lt_of_le hi hm
  have hg_i := congrArg (fun v : EuclideanSpace ℝ (Fin 8) => v ⟨i, hk_lt⟩) hgx
  simpa [g, hi] using hg_i

end Reduction

end BorsukCP2
