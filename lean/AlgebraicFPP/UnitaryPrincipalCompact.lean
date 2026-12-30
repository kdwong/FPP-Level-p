import AlgebraicFPP.UnitaryBorelSpan
import AlgebraicFPP.InducedSeparatingEvaluation
import AlgebraicFPP.Symplectic.NormalizedCoefficient
import AlgebraicFPP.CompactEvaluationMultiplicities

/-! Admissibility in the compact realization of the unitary block principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

/-- A scalar coefficient whose compact translates separate the principal
series, together with admissibility of its compact restriction. -/
theorem principal_compact_evaluation (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    FiniteTypeMultiplicities Z.coaction ∧
    ∃ f : Z.V →ₗ[ℂ] ℂ, ∀ v, (∀ k, f (Z.compactAction k v) = 0) → v = 0 := by
  obtain ⟨W,M,e,hW,hM,he⟩ := hZ
  obtain ⟨b,_,hb⟩ := separating_induced_evaluation Q.splitCompactRestriction
    (LieSubalgebra.inclusion Q.borel_le) Q.borel_compact_span hM (Z := Z) (e := e) he
  obtain ⟨a⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hW.1
  let f := a.symm.toLinearMap.comp b
  have hf (v) (hv : ∀ k, f (Z.compactAction k v) = 0) : v = 0 :=
    hb v fun k ↦ a.symm.injective ((hv k).trans (map_zero _).symm)
  exact ⟨finite_multiplicities_of_evaluation (Z := Z) f hf,f,hf⟩

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
