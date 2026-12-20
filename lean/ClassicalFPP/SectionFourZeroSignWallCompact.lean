import ClassicalFPP.SectionFourSignCoordinateEvaluation
import ClassicalFPP.SectionFourSignCircleParity
import ClassicalFPP.SectionFourComplexOrthogonalPlane
import ClassicalFPP.SectionFourSplitCoordinateDecomposition
import ClassicalFPP.SectionFourLemma47SplitPointSeparation
import ClassicalFPP.SectionFourOrdinaryCompactChangeOfBasis
import ClassicalFPP.SectionFourSplitFlagCrossings
import ClassicalFPP.SectionFourTrivialSignedLevi
import ClassicalFPP.SectionFourCentralZeroFineClassification

/-! Compact point separation for the actual signed line-only walls. -/

noncomputable section

open Matrix ClassicalFPP.RationalComodule
open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The point of the original inducing sign group with negative
coordinates exactly on `U`. -/
def zeroSignPointOfSubset (U : Finset (Fin n)) : ZeroSignCoordinateAlgebra n →ₐ[ℂ] ℂ :=
  SignCoordinateEvaluation.point U

theorem zeroSignPointOfSubset_coordinate (U : Finset (Fin n)) (i : Fin n) :
    zeroSignPointOfSubset U (zeroSignCoordinate n i) = if i ∈ U then -1 else 1 := by
  exact SignCoordinateEvaluation.point_coordinate U i

/-- The original inducing character acts on a sign point by the
product of the signs on the prescribed inducing subset. -/
theorem centralSubsetSignModule_atPoint_subset (S U : Finset (Fin n)) (v : ℂ) :
    atPoint (zeroSignPointOfSubset U) (centralSubsetSignModule S).coaction v =
      (-1 : ℂ) ^ (S ∩ U).card • v := by
  have hpoint : zeroSignPointOfSubset U (∏ i ∈ S, zeroSignCoordinate n i) =
      (-1 : ℂ) ^ (S ∩ U).card := SignCoordinateEvaluation.point_character S U
  change LinearMap.tensorComponent (zeroSignPointOfSubset U).toLinearMap
    ((centralSubsetSignModule S).coact v) = _
  rw [centralSubsetSignModule_coact]
  change LinearMap.tensorComponent (zeroSignPointOfSubset U).toLinearMap
    (v ⊗ₜ[ℂ] ∏ i ∈ S, zeroSignCoordinate n i) = _
  rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, hpoint]

theorem zeroSignWallParity_evaluation (S : Finset (Fin n)) (p q : Fin n ⊕ Fin n) (v : ℂ) :
    atPoint (zeroSignPointOfSubset (zeroSignWallActiveAxes p q)) (centralSubsetSignModule S).coaction v =
      (-1 : ℂ) ^ zeroSignWallParity S p q • v := by
  rw [centralSubsetSignModule_atPoint_subset]
  let m := (S ∩ zeroSignWallActiveAxes p q).card
  change (-1 : ℂ) ^ m • v = (-1 : ℂ) ^ (m % 2) • v
  conv_lhs => rw [← Nat.mod_add_div m 2, pow_add, pow_mul]
  norm_num

/-- A nonnegative split diagonal in its original residual and
positive-grade block coordinates, with no bound on block dimensions. -/
theorem exists_nonnegativeSplitBlockCoordinates (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    let Z := {i : Fin n // x i = 0}
    let N := {i : Fin n // x i ≠ 0}
    let J := Set.range (fun i : N ↦ x i.val)
    let g (i : N) : J := ⟨x i.val, i, rfl⟩
    let F (a : J) := {i : N // g i = a}
    ∃ e : Z ⊕ Sigma F ≃ Fin n,
      lemma47SplitAxis F e Subtype.val = x ∧ ∀ a : J, 0 < a.val := by
  simpa only [lemma47SplitAxis, SplitCoordinateDecomposition.axis] using
    SplitCoordinateDecomposition.exists_nonnegativeSplitBlockCoordinates x hx

/-- A signed nonzero eigenspace has one axis for each ordinary axis
with the corresponding absolute grade. -/
def splitSignedFibreAbsEquiv (c : Fin n → ℝ) {t : ℝ} (ht : t ≠ 0) :
    lemma47SplitFibre c t ≃ {i : Fin n // |c i| = |t|} := by
  exact SplitCoordinateDecomposition.signedFibreAbsEquiv c ht

/-- A nonnegative split diagonal with positive blocks of size at most
two has the existing product description by residual, plane, and line
compact factors. The number of zero coordinates is arbitrary. -/
theorem exists_smallSplitBlockCoordinates
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsmall : ∀ t > 0, Nat.card {i : Fin n // x i = t} ≤ 2) :
    ∃ (m R j : ℕ) (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j 0) ≃ Fin n)
      (d : Lemma47SplitBlock R j 0 → ℝ),
      (∀ a, 0 < d a) ∧ Function.Injective d ∧ lemma47SplitAxis _ e d = x := by
  obtain ⟨m, R, j, e, d, hp, hd, he⟩ :=
    SplitCoordinateDecomposition.exists_smallSplitBlockCoordinates x hx hsmall
  refine ⟨m, R, j, e, d, hp, hd, ?_⟩
  exact he

theorem splitCompactAlgebraicPointsSeparate_of_small_blocks
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hsmall : ∀ t > 0, Nat.card {i : Fin n // x i = t} ≤ 2) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x) := by
  obtain ⟨m, R, j, e, d, hp, hd, rfl⟩ := exists_smallSplitBlockCoordinates x hx hsmall
  exact lemma47SplitCompactAlgebraicPointsSeparate (R := R) (j := j) (b := 0) (m := m) e d hp hd

theorem splitCompactAlgebraicPointsSeparate_of_small_absolute_blocks
    (c : Fin n → ℝ) (hsmall : ∀ t > 0, Nat.card {i : Fin n // |c i| = t} ≤ 2) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) := by
  let x (i : Fin n) := |c i|
  let Q := splitFlagSignChange (fun i ↦ decide (c i < 0))
  have hQ : Q.val.transpose * Q.val = 1 :=
    (Matrix.mem_orthogonalGroup_iff' _ _).mp (splitFlagSignChange_orthogonal _)
  have he : Q.val * (lemma47OriginalSplitElement c).val * Q⁻¹.val =
      (lemma47OriginalSplitElement x).val := splitFlagSignChange_conjugates_diagonal c
  let E := splitCompactConjugateAlgEquiv c x Q hQ he
  intro u v huv
  apply E.symm.injective
  apply splitCompactAlgebraicPointsSeparate_of_small_blocks x (fun i ↦ abs_nonneg (c i)) hsmall
  intro f
  exact huv (f.comp E.symm.toAlgHom)

/-- The actual compact algebra at a signed line-only wall is separated
by its complex points. Compact quarter turns transport the positive
block description back to the original signed diagonal. -/
theorem zeroSignWallCompactAlgebraicPointsSeparate {c : Fin n → ℝ} {p q : Fin n ⊕ Fin n}
    (hpq : p ≠ q) (hc : OrdinaryInduction.splitDiagonalWeights (R := ℝ) c p =
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c q)
    (hs : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
      OrdinaryInduction.splitDiagonalWeights (R := ℝ) c u =
        OrdinaryInduction.splitDiagonalWeights (R := ℝ) c v →
      ∀ k, (k = Sum.elim id id p ∨ k = Sum.elim id id q) ↔
        (k = Sum.elim id id u ∨ k = Sum.elim id id v)) :
    AlgebraicPointsSeparate (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate c) := by
  classical
  apply splitCompactAlgebraicPointsSeparate_of_small_absolute_blocks c
  intro t _
  simpa only [Nat.card_eq_fintype_card] using signedFlagWall_absolute_fiber_card_le_two hpq hc hs t

end ClassicalFPP.SectionFour
