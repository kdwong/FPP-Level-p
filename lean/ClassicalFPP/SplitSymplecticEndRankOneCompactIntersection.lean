import ClassicalFPP.SplitSymplecticEndRankOneCompactRealization
import ClassicalFPP.SplitSymplecticEndRankOneModulus

/-!
# The normalized rank-one character on the compact intersection

An upper-triangular orthogonal matrix of determinant one has line scalar
of absolute value one. Thus the normalized inducing character is trivial
on the compact--parabolic intersection.
-/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open ClassicalFPP.SplitSymplecticEnd ClassicalFPP.NormalizedParabolic
open scoped Matrix Manifold ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem rankOne_compact_intersection_lineScalar_sq_one
    (c : (realLineParabolic 1 0).comap
      (symplecticOrthogonalSubgroup (Fin 1)).subtype) :
    realLineScalar 1 0
      ((symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
        (realLineParabolic 1 0) c) ^ 2 = 1 := by
  let p : realLineParabolic 1 0 :=
    (symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
      (realLineParabolic 1 0) c
  let A := (real_symplectic_fin_one_SL2_homeomorph p.val).val
  have hp : A 1 0 = 0 :=
    (rank_one_real_line_parabolic_iff_SL2_upper_triangular p.val).mp p.property
  have hK : p.val ∈ symplecticOrthogonalSubgroup (Fin 1) := c.val.property
  have ho : A ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    (rank_one_symplectic_compact_iff_SL2_orthogonal p.val).mp hK
  have horth := (Matrix.mem_orthogonalGroup_iff' (A := A)).mp ho
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) horth
  have hs : (A 0 0) ^ 2 = 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, hp] at h00
    nlinarith
  simpa only [rank_one_realLineScalar_eq_SL2_upper_left] using hs

theorem rankOne_logRealLineCharacter_compact :
    (logRealLineCharacter 1 0).comp
      ((symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
        (realLineParabolic 1 0)) = 1 := by
  ext c
  apply Multiplicative.toAdd.injective
  change Real.log (realLineScalar 1 0
    ((symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
      (realLineParabolic 1 0) c)) = 0
  have hs := rankOne_compact_intersection_lineScalar_sq_one c
  have hn := realLineScalar_ne_zero 1 0
    ((symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
      (realLineParabolic 1 0) c)
  have hl := congrArg Real.log hs
  rw [pow_two, Real.log_mul hn hn, Real.log_one] at hl
  linarith

theorem rankOneOriginalInducingRepresentation_compact (x : ℂ) :
    (rankOneOriginalInducingRepresentation x).comp
      ((symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
        (realLineParabolic 1 0)) =
      Representation.trivial ℂ
        ((realLineParabolic 1 0).comap
          (symplecticOrthogonalSubgroup (Fin 1)).subtype) ℂ := by
  change (inducing (1 : realLineParabolic 1 0 →* PUnit.{1})
      (logRealLineCharacter 1 0)
      (Representation.trivial ℂ PUnit.{1} ℂ)
      (Algebra.linearMap ℝ ℂ) (x • Algebra.linearMap ℝ ℂ)).comp
        ((symplecticOrthogonalSubgroup (Fin 1)).subtype.subgroupComap
          (realLineParabolic 1 0)) = _
  rw [inducing_comp _ _ _ _ _ _ rankOne_logRealLineCharacter_compact]
  rfl

theorem exists_rankOneOriginal_trivialCompact_realization
    (n : ℕ)
    [ChartedSpace (Fin n → ℝ) (symplecticOrthogonalSubgroup (Fin 1))]
    [LieGroup 𝓘(ℝ, Fin n → ℝ) ∞ (symplecticOrthogonalSubgroup (Fin 1))]
    (x : ℂ) :
    letI := rankOneSymplecticChartedSpace
    letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
    let B := realLineParabolic 1 0
    let K := symplecticOrthogonalSubgroup (Fin 1)
    let C := B.comap K.subtype
    let P := rankOneOriginalPrincipalSeries x
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, Fin n → ℝ)
      (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
    ∃ e : Representation.Equiv P.toRepresentation Q.toRepresentation,
      ∀ (f : P.toSubmodule) (u : K),
        (e f).val.val u = f.val.val (u : Matrix.symplecticGroup (Fin 1) ℝ) := by
  letI := rankOneSymplecticChartedSpace
  letI : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Matrix.symplecticGroup (Fin 1) ℝ) := rankOneSymplecticLieGroup
  dsimp only
  rw [← rankOneOriginalInducingRepresentation_compact x]
  exact exists_rankOneOriginal_compact_realization n x
