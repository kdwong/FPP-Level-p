import AlgebraicFPP.UnitarySubquotientSplitting
import AlgebraicFPP.HCRealPointHermitianPairForm

/-! The invariant positive form on a Harish-Chandra subquotient. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace ABPTV
open RationalComodule

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  [R : P.pairCoordinates.Presentation]

/-- A Harish-Chandra subquotient of a unitarizable admissible
representation is unitarizable and admits a splitting by maps of
the original pair. -/
theorem unitary_summand_of_subquotient (hP : P.AdjointDefinedOverReal)
    {S : Representations.{0} P.pairCoordinates}
    (hu : S.IsUnitarizable (P.pairCoordinatesConjugation hP))
    (ha : FiniteTypeMultiplicities S.coaction)
    {J : HC.{0} R.pair} (hJ : J.obj.IsSubquotient S) :
    IsUnitarizable R J ∧ ∃ (i : J.obj ⟶ S) (p : S ⟶ J.obj), i ≫ p = 𝟙 J.obj := by
  obtain ⟨i,p,h⟩ := Representations.summand_of_unitary_subquotient hu ha hJ
  refine ⟨?_,i,p,h⟩
  obtain ⟨H,hpos⟩ := hu
  let G := InvariantHermitianForm.ofPairForm J hP (H.pullback i)
  refine ⟨G,fun v hv ↦ hpos (GK.linear i v) ?_⟩
  intro he
  apply hv
  have h₀ : GK.linear p (GK.linear i v) = v :=
    LinearMap.congr_fun (congrArg GK.linear h) v
  rw [← h₀,he,map_zero]

end ABPTV

end ClassicalFPP
