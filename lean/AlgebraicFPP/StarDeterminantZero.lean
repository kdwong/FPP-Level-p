import AlgebraicFPP.StarDeterminantSeries
import ClassicalFPP.SectionEightDeterminantZero
import ClassicalFPP.SectionEightDeterminantSeriesLowest
import ClassicalFPP.SectionEightDeterminantLowest
import AlgebraicFPP.HCUnitarySubquotient

/-! The normalized series at zero exponent and its distinguished direct summand. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
open RationalComodule SectionEight OrdinaryGrading SectionNine

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {D : CompactWeightData P} {n : ℕ} [Nontrivial (Fin n)]
  {C : StarCoordinates D n} {z : Fin n → ℝ}
  (T : DiagonalChamber C z) {r δ : ℕ} (hd : n = 2*(r+1)+δ)
  {x : Fin (r+1) → ℝ} {t ε : ℤ}

local notation "twist₀" => (t:ℝ)/2
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [R : P.pairCoordinates.Presentation]
  {X : HC.{0} R.pair} {μ : CompactType A}
local notation "Y" => inCoordinates R X

/-- At zero exponent the full normalized determinant series is
unitarizable. Its unique simple constituent containing the determinant
type is a direct summand. The determinant type is lowest in each
representation and occurs there with multiplicity one. -/
theorem star_determinant_zero (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal) (hD : D.HasKillingNorm)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t))) :
    ∃ S : Representations.{0} P.pairCoordinates, C.IsDeterminantSeries hd K hP hr t 0 μ S ∧
      FiniteTypeMultiplicities S.coaction ∧ S.IsUnitarizable (P.pairCoordinatesConjugation hP) ∧
      D.IsLowest S.coaction μ ∧ μ.OccursOnce S.coaction ∧
      ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient S ∧ IsUnitarizable R J ∧
        (∃ (i : J.obj ⟶ S) (p : S ⟶ J.obj), i ≫ p = 𝟙 J.obj) ∧
        D.IsLowest (inCoordinates R J).coaction μ ∧ μ.OccursOnce (inCoordinates R J).coaction ∧
        HasInfinitesimalCharacter J.obj.lieAction
          (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) 0)) ∧
        ∀ M : HC.{0} R.pair, Simple M → μ.Occurs (inCoordinates R M).coaction →
          HasInfinitesimalCharacter M.obj.lieAction
            (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) 0)) →
          Nonempty (M ≅ J) := by
  obtain ⟨S,hS,ho,J,hJ,hq,hμ,hm,hχ,hu⟩ :=
    star_determinant_constituent T hd K hK hP hr hδ ht hw 0
  have ha := C.determinant_series_admissible hd T hδ K hP hr hS
  have hs := C.determinant_zero_unitary hd T hδ K hP hr hS
  obtain ⟨hj,hproj⟩ := unitary_summand_of_subquotient hP hs ha (J := J) hq
  exact ⟨S,hS,ha,hs,C.determinant_series_lowest hd T hδ hK K hP hr hD ht hS hw,
    ho,J,hJ,hq,hj,hproj,C.determinant_lowest hD hK ht hJ hμ hw,hm,hχ,hu⟩

end ClassicalFPP.ABPTV
