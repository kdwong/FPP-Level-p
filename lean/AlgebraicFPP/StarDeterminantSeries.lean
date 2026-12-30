import ClassicalFPP.SectionEightDeterminantSeriesExistence
import ClassicalFPP.SectionEightDeterminantConstituent
import ClassicalFPP.SectionEightDeterminantSeriesCharacter
import ClassicalFPP.SectionEightDeterminantIdentification

/-! The selected simple subquotient of the full normalized series. -/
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

/-- The simple spherical constituent twisted by the allowed determinant
character. Its multiplicity is one, and every simple module with the
same infinitesimal character and compact line is isomorphic to it. -/
theorem star_determinant_constituent (K : CompactRealization A)
    (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)
    (hP : P.AdjointDefinedOverReal)
    (hr : ∀ i, complexificationConjugation g (C.splitAxis hd i) = C.splitAxis hd i)
    (hδ : δ ≤ 1) (ht : -1 ≤ t ∧ t ≤ 1)
    (hw : D.IsHighestWeight μ (C.weight (fun _ ↦ t))) (x : Fin (r+1) → ℝ) :
    ∃ S : Representations.{0} P.pairCoordinates, C.IsDeterminantSeries hd K hP hr t x μ S ∧
      μ.OccursOnce S.coaction ∧ ∃ J : HC.{0} R.pair, Simple J ∧ J.obj.IsSubquotient S ∧
        μ.Occurs (inCoordinates R J).coaction ∧ μ.OccursOnce (inCoordinates R J).coaction ∧
        HasInfinitesimalCharacter J.obj.lieAction
          (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)) ∧
        ∀ M : HC.{0} R.pair, Simple M → μ.Occurs (inCoordinates R M).coaction →
          HasInfinitesimalCharacter M.obj.lieAction
            (T.ordinaryCartan.centralCharacter (T.ordinaryParameter hd ((t:ℂ)/2) x)) →
          Nonempty (M ≅ J) := by
  obtain ⟨S,hS⟩ := C.determinant_series hd T hδ hK K hP hr ht hw x
  obtain ⟨hs,J,hJ,hq,hj,hj'⟩ := C.determinant_constituent hd T hδ K hP hr hS
  have hχ := C.determinant_subquotient_character hd T hδ hK K hP hr hS hq
  refine ⟨S,hS,hs,J,hJ,hq,hj,hj',hχ,?_⟩
  intro M hM hm hχM
  exact C.determinant_identification hd T hδ K hP hr hS hM hJ hm hj hχM hχ

end ClassicalFPP.ABPTV
