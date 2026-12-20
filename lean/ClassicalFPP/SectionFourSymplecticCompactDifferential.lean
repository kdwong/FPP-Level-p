import ClassicalFPP.SectionFourSymplecticPhaseLie
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCompactLieStructure

/-! Both actual compact matrix differentials and their negative-transpose
comparison, for the original real orthogonal symplectic group. -/

noncomputable section
open Matrix Langlands.RealCoveringGroups
open scoped ContDiff Manifold Matrix.Norms.Operator

set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {I : Type*} [Fintype I] [LinearOrder I]
local notation "KR" => symplecticOrthogonalSubgroup I
local notation "M" => Matrix I I ℂ

section SmoothEntries

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup I)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup I)]
  [LieGroup J ∞ ↥(symplecticOrthogonalSubgroup I)]
  [T2Space ↥(symplecticOrthogonalSubgroup I)]

/-- Smoothness of the original real matrix entries constructs both
faithful compact matrix Lie differentials. Their relation is negative
transpose, and both derivatives are computed on every smooth curve. -/
theorem exists_symplecticRealCompactDifferentials
    (hEntry : ∀ p q, ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun g : KR ↦ g.val.val p q)) :
    ∃ (D Q : GroupLieAlgebra J KR →ₗ⁅ℝ⁆ M),
      Function.Injective D ∧ Function.Injective Q ∧
      (∀ X, Q X = -(D X).transpose) ∧
      (∀ (η : ℝ → KR) (_hs : ContMDiff 𝓘(ℝ, ℝ) J ∞ η) (h₀ : η 0 = 1)
        (i j : I), HasDerivAt (fun t ↦
          (symplecticComplexCompactEquiv (symplecticRealCompactInclusion (η t))).val i j)
          (D (rootCompactGenerator η h₀) i j) 0) ∧
      (∀ (η : ℝ → KR) (_hs : ContMDiff 𝓘(ℝ, ℝ) J ∞ η) (h₀ : η 0 = 1)
        (i j : I), HasDerivAt (fun t ↦ (symplecticRealCompactConjugate (η t)).val i j)
          (Q (rootCompactGenerator η h₀) i j) 0) := by
  obtain ⟨Q, hQi, hQ⟩ := exists_typeC_conjugateComplexLieDifferential hEntry
  have hskew := typeC_conjugateComplexLieDifferential_skewHermitian Q hQ
  let D : GroupLieAlgebra J KR →ₗ⁅ℝ⁆ M :=
    { toFun X := -(Q X).transpose
      map_add' X Y := by simp [map_add]; abel
      map_smul' r X := by simp [map_smul]
      map_lie' {X Y} := by
        rw [Q.map_lie]
        change -(Q X * Q Y - Q Y * Q X).transpose =
          (-(Q X).transpose) * (-(Q Y).transpose) -
            (-(Q Y).transpose) * (-(Q X).transpose)
        simp [Matrix.transpose_sub, Matrix.transpose_mul] }
  have hDi : Function.Injective D := by
    intro X Y he
    apply hQi
    have ht := congrArg (fun A : M ↦ -A.transpose) he
    simpa [D] using ht
  refine ⟨D, Q, hDi, hQi, ?_, ?_, ?_⟩
  · intro X
    simp [D]
  · intro η hs h₀ i j
    have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hQ η hs h₀ i j)
    have he : (fun t : ℝ ↦ Complex.conjCLE (typeCConjugateComplexMatrix (η t) i j)) =
        (fun t ↦
          (symplecticComplexCompactEquiv (symplecticRealCompactInclusion (η t))).val i j) := by
      funext t
      rw [symplecticRealCompact_coordinate]
      change star (star (symplecticOrthogonalComplexMatrix (η t) i j)) = _
      exact star_star _
    have ht := congrArg (fun A : M ↦ A j i) (hskew (rootCompactGenerator η h₀))
    change star (Q (rootCompactGenerator η h₀) i j) =
      -(Q (rootCompactGenerator η h₀) j i) at ht
    change HasDerivAt (fun t : ℝ ↦ Complex.conjCLE (typeCConjugateComplexMatrix (η t) i j))
      (star (Q (rootCompactGenerator η h₀) i j)) 0 at hd
    rw [he, ht] at hd
    exact hd
  · intro η hs h₀ i j
    exact hQ η hs h₀ i j

end SmoothEntries

/-- For the original matrix subgroup topology, every finite-dimensional
Lie structure has the two actual differentials and their comparison.
Smoothness of the defining entries follows from the original matrix
inclusion and is not an additional hypothesis. -/
theorem exists_symplecticOriginalCompactDifferentials
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V ↥(symplecticOrthogonalSubgroup I)]
    [LieGroup 𝓘(ℝ, V) ∞ ↥(symplecticOrthogonalSubgroup I)] :
    ∃ (D Q : GroupLieAlgebra 𝓘(ℝ, V) KR →ₗ⁅ℝ⁆ M),
      Function.Injective D ∧ Function.Injective Q ∧
      (∀ X, Q X = -(D X).transpose) ∧
      (∀ (η : ℝ → KR) (_hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ η) (h₀ : η 0 = 1)
        (i j : I), HasDerivAt (fun t ↦
          (symplecticComplexCompactEquiv (symplecticRealCompactInclusion (η t))).val i j)
          (D (rootCompactGenerator η h₀) i j) 0) ∧
      (∀ (η : ℝ → KR) (_hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ η) (h₀ : η 0 = 1)
        (i j : I), HasDerivAt (fun t ↦ (symplecticRealCompactConjugate (η t)).val i j)
          (Q (rootCompactGenerator η h₀) i j) 0) := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  exact exists_symplecticRealCompactDifferentials
    (fun p q ↦ contMDiff_symplecticOrthogonalSubgroup_entry p q)

end ClassicalFPP.SectionFour
