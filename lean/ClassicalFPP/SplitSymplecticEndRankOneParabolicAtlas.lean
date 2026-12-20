import ClassicalFPP.SplitSymplecticEndRankOnePrincipalSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Coordinates on the original rank-one real-line parabolic

An element of the original parabolic is determined by its two entries in
the upper row under the explicit special-linear identification. The first
entry is nonzero, and the lower-right entry is its inverse.
-/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open ClassicalFPP.SplitSymplecticEnd
open Topology
open scoped Matrix Manifold ContDiff

set_option autoImplicit false

namespace ClassicalFPP.SplitSymplecticEnd

/-- The open coordinate domain for the original rank-one parabolic. -/
def rankOneParabolicCoordDomain : Set (ℝ × ℝ) := {q | q.1 ≠ 0}

private theorem coord_domain_open : IsOpen rankOneParabolicCoordDomain := by
  change IsOpen (Prod.fst ⁻¹' {a : ℝ | a ≠ 0})
  exact isOpen_ne.preimage continuous_fst

private def upperSL2 (q : rankOneParabolicCoordDomain) :
    RealCoveringGroup.RealSL 2 :=
  ⟨!![q.val.1, q.val.2; 0, q.val.1⁻¹], by
    rw [Matrix.det_fin_two]
    change q.val.1 * q.val.1⁻¹ - q.val.2 * 0 = 1
    have hq : q.val.1 ≠ 0 := q.property
    simp [hq]⟩

private def fromCoord (q : rankOneParabolicCoordDomain) :
    realLineParabolic 1 0 :=
  ⟨real_symplectic_fin_one_SL2_homeomorph.symm (upperSL2 q), by
    rw [rank_one_real_line_parabolic_iff_SL2_upper_triangular]
    rw [real_symplectic_fin_one_SL2_homeomorph.apply_symm_apply]
    rfl⟩

private def toCoord (p : realLineParabolic 1 0) : rankOneParabolicCoordDomain :=
  ⟨((real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0,
      (real_symplectic_fin_one_SL2_homeomorph p.val).val 0 1), by
    have h10 := (rank_one_real_line_parabolic_iff_SL2_upper_triangular p.val).mp p.property
    have hd := (real_symplectic_fin_one_SL2_homeomorph p.val).property
    rw [Matrix.det_fin_two] at hd
    intro h0
    have ha : (real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0 = 0 := h0
    simp [ha, h10] at hd⟩

private theorem from_to (p : realLineParabolic 1 0) :
    fromCoord (toCoord p) = p := by
  apply Subtype.ext
  apply real_symplectic_fin_one_SL2_homeomorph.injective
  apply Subtype.ext
  ext i j
  have h10 := (rank_one_real_line_parabolic_iff_SL2_upper_triangular p.val).mp p.property
  have hd := (real_symplectic_fin_one_SL2_homeomorph p.val).property
  rw [Matrix.det_fin_two] at hd
  have h00 : (real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0 ≠ 0 :=
    (toCoord p).property
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · exact h10.symm
  · change ((real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0)⁻¹ =
      (real_symplectic_fin_one_SL2_homeomorph p.val).val 1 1
    rw [h10, mul_zero, sub_zero] at hd
    exact inv_eq_of_mul_eq_one_right hd

private theorem to_from (q : rankOneParabolicCoordDomain) :
    toCoord (fromCoord q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · rfl

private theorem continuous_toCoord : Continuous toCoord := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : realLineParabolic 1 0 ↦
    ((real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0,
      (real_symplectic_fin_one_SL2_homeomorph p.val).val 0 1))
  have hE : Continuous (fun p : realLineParabolic 1 0 ↦
      real_symplectic_fin_one_SL2_homeomorph p.val) :=
    real_symplectic_fin_one_SL2_homeomorph.continuous.comp continuous_subtype_val
  fun_prop

private theorem continuous_upperSL2 : Continuous upperSL2 := by
  apply continuous_induced_rng.mpr
  change Continuous (fun q : rankOneParabolicCoordDomain ↦
    (!![q.val.1, q.val.2; 0, q.val.1⁻¹] : Matrix (Fin 2) (Fin 2) ℝ))
  have hq (q : rankOneParabolicCoordDomain) : q.val.1 ≠ 0 := q.property
  fun_prop (disch := exact hq _)

private theorem continuous_fromCoord : Continuous fromCoord := by
  apply continuous_induced_rng.mpr
  change Continuous (fun q : rankOneParabolicCoordDomain ↦
    real_symplectic_fin_one_SL2_homeomorph.symm (upperSL2 q))
  exact real_symplectic_fin_one_SL2_homeomorph.symm.continuous.comp
    continuous_upperSL2

/-- The original rank-one line parabolic is homeomorphic to the open set
of pairs `(a,b)` with `a ≠ 0`. -/
def rankOneParabolicCoordHomeomorph :
    realLineParabolic 1 0 ≃ₜ rankOneParabolicCoordDomain where
  toFun := toCoord
  invFun := fromCoord
  left_inv := from_to
  right_inv := to_from
  continuous_toFun := continuous_toCoord
  continuous_invFun := continuous_fromCoord

/-- The two upper-row coordinates form an open embedding into the real
plane. -/
theorem rankOneParabolicCoordinates_isOpenEmbedding :
    IsOpenEmbedding (fun p : realLineParabolic 1 0 ↦
      (rankOneParabolicCoordHomeomorph p).val) :=
  coord_domain_open.isOpenEmbedding_subtypeVal.comp
    rankOneParabolicCoordHomeomorph.isOpenEmbedding

/-- The smooth atlas determined by the original parabolic's upper-row
matrix entries. -/
instance rankOneParabolicChartedSpace :
    ChartedSpace (ℝ × ℝ) (realLineParabolic 1 0) :=
  rankOneParabolicCoordinates_isOpenEmbedding.singletonChartedSpace

instance rankOneParabolicIsManifold :
    IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ (realLineParabolic 1 0) :=
  rankOneParabolicCoordinates_isOpenEmbedding.isManifold_singleton

private theorem contMDiff_parabolicCoordinates :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : realLineParabolic 1 0 ↦
        (rankOneParabolicCoordHomeomorph p).val) :=
  contMDiff_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding

private theorem parabolic_lower_right (p : realLineParabolic 1 0) :
    (real_symplectic_fin_one_SL2_homeomorph p.val).val 1 1 =
      ((real_symplectic_fin_one_SL2_homeomorph p.val).val 0 0)⁻¹ := by
  have h10 := (rank_one_real_line_parabolic_iff_SL2_upper_triangular p.val).mp p.property
  have hd := (real_symplectic_fin_one_SL2_homeomorph p.val).property
  rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hd
  exact (inv_eq_of_mul_eq_one_right hd).symm

private theorem parabolicCoord_mul (p q : realLineParabolic 1 0) :
    (toCoord (p * q)).val =
      ((toCoord p).val.1 * (toCoord q).val.1,
        (toCoord p).val.1 * (toCoord q).val.2 +
          (toCoord p).val.2 * (toCoord q).val.1⁻¹) := by
  apply Prod.ext
  · change (real_symplectic_fin_one_SL2_homeomorph (p.val * q.val)).val 0 0 = _
    rw [map_mul]
    simp [toCoord, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two,
      (rank_one_real_line_parabolic_iff_SL2_upper_triangular q.val).mp q.property]
  · change (real_symplectic_fin_one_SL2_homeomorph (p.val * q.val)).val 0 1 = _
    rw [map_mul]
    simp [toCoord, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, parabolic_lower_right q]

private theorem parabolicCoord_inv (p : realLineParabolic 1 0) :
    (toCoord p⁻¹).val =
      ((toCoord p).val.1⁻¹, -(toCoord p).val.2) := by
  apply Prod.ext
  · change (real_symplectic_fin_one_SL2_homeomorph p.val⁻¹).val 0 0 = _
    rw [map_inv]
    simp [toCoord, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      parabolic_lower_right p]
  · change (real_symplectic_fin_one_SL2_homeomorph p.val⁻¹).val 0 1 = _
    rw [map_inv]
    simp [toCoord, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- The original rank-one real-line parabolic is a real Lie group in its
upper-row matrix coordinates. -/
instance rankOneParabolicLieGroup :
    LieGroup 𝓘(ℝ, ℝ × ℝ) ∞ (realLineParabolic 1 0) := by
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : realLineParabolic 1 0 ↦ (toCoord p).val.1) :=
    contDiff_fst.contMDiff.comp contMDiff_parabolicCoordinates
  have hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : realLineParabolic 1 0 ↦ (toCoord p).val.2) :=
    contDiff_snd.contMDiff.comp contMDiff_parabolicCoordinates
  exact {
    contMDiff_mul := by
      apply ContMDiff.of_comp_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding
      have heq : (fun pq : realLineParabolic 1 0 × realLineParabolic 1 0 ↦
          (toCoord (pq.1 * pq.2)).val) =
        (fun pq ↦ ((toCoord pq.1).val.1 * (toCoord pq.2).val.1,
          (toCoord pq.1).val.1 * (toCoord pq.2).val.2 +
            (toCoord pq.1).val.2 * (toCoord pq.2).val.1⁻¹)) := by
        funext pq
        exact parabolicCoord_mul pq.1 pq.2
      change ContMDiff _ _ ∞ (fun pq : realLineParabolic 1 0 × realLineParabolic 1 0 ↦
        (toCoord (pq.1 * pq.2)).val)
      rw [heq]
      exact ((ha.comp contMDiff_fst).mul (ha.comp contMDiff_snd)).prodMk_space
        (((ha.comp contMDiff_fst).mul (hb.comp contMDiff_snd)).add
          ((hb.comp contMDiff_fst).mul
            ((ha.comp contMDiff_snd).inv₀ (fun pq ↦ (toCoord pq.2).property))))
    contMDiff_inv := by
      apply ContMDiff.of_comp_isOpenEmbedding rankOneParabolicCoordinates_isOpenEmbedding
      change ContMDiff _ _ ∞ (fun p : realLineParabolic 1 0 ↦ (toCoord p⁻¹).val)
      have heq : (fun p : realLineParabolic 1 0 ↦ (toCoord p⁻¹).val) =
          fun p ↦ ((toCoord p).val.1⁻¹, -(toCoord p).val.2) := by
        funext p
        exact parabolicCoord_inv p
      rw [heq]
      exact (ha.inv₀ (fun p ↦ (toCoord p).property)).prodMk_space hb.neg }

/-- The inclusion of the original rank-one line parabolic in the original
symplectic group is smooth for their matrix Lie group structures. -/
theorem rankOneParabolic_inclusion_smooth :
    letI := rankOneSymplecticChartedSpace
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Subgroup.subtype (realLineParabolic 1 0)) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  exact TauCeti.Lie.contMDiff_of_continuous_monoidHom
    (Subgroup.subtype (realLineParabolic 1 0)) continuous_subtype_val

/-- The logarithm of the absolute active-line scalar is smooth on the
original rank-one parabolic. -/
theorem rankOneParabolic_log_smooth :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : realLineParabolic 1 0 ↦
        (logRealLineCharacter 1 0 p).toAdd) := by
  change ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
    (fun p : realLineParabolic 1 0 ↦ Real.log (toCoord p).val.1)
  have ha : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : realLineParabolic 1 0 ↦ (toCoord p).val.1) :=
    contDiff_fst.contMDiff.comp contMDiff_parabolicCoordinates
  have hne (p : realLineParabolic 1 0) : (toCoord p).val.1 ≠ 0 :=
    (toCoord p).property
  intro p
  exact ((Real.contDiffAt_log.mpr (hne p)).contMDiffAt).comp p (ha p)

end ClassicalFPP.SplitSymplecticEnd
