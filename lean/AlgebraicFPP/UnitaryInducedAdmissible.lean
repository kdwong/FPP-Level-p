import AlgebraicFPP.InductionStageAdmissible
import AlgebraicFPP.UnitaryInducedRealization
import AlgebraicFPP.UnitaryInflatedHeight
import AlgebraicFPP.UnitaryPrincipalCompact
import AlgebraicFPP.UnitaryPrincipalScalar
import ClassicalFPP.RelativeInflationActions
import ClassicalFPP.CompactFiniteMultiplicityCuts
import SharedGK.Subquotients.FiniteSources

/-! Admissibility of normalized block induction from a principal series. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1401000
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

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q

/-- Normalized inflation changes the compact action by a determinant
character and thus preserves admissibility. -/
theorem inflateBlock_admissible (Z : Representations.{0} Q.leviPair)
    (hZ : FiniteTypeMultiplicities Z.coaction) :
    (Q.inflateBlock.obj Z).CompactAdmissible := by
  let N := Q.relativeData Q.connected
  intro V _ _ _ c
  letI := c
  let H (γ : TauCeti.Comodule ℂ B Z.V) : Prop :=
    letI := γ
    Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B V Z.V)
  exact Eq.mpr (congrArg H (N.normalizedInflationFunctor_coaction Z))
    (finite_hom_twist_of_finiteMultiplicity Q.leviPairPresentation.separates
      N.determinant.value Z.coaction c (finite_hom_finite_source Z.coaction hZ))

/-- The scalar height condition implies finite multiplicities in
every degree of derived compact induction. -/
theorem induceBlock_admissible (Z : Representations.{0} Q.leviPair)
    (ht : Q.HasHeightScalar Z) (hZ : FiniteTypeMultiplicities Z.coaction) (n : ℕ) :
    (Q.stage.induced n (Q.inflateBlock.obj Z)).CompactAdmissible := by
  letI := R.pair.finite
  obtain ⟨a,_,hs⟩ := Q.inflated_height Z _ ht (Q.inflateBlock_spec Z)
  exact a.induced_admissible _ _ hs (Q.inflateBlock_admissible Z hZ) n

theorem principal_induced_admissible (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (hZ : Q.IsPrincipalSeries Z) :
    FiniteTypeMultiplicities (Q.induceBlock Z).coaction := by
  intro n c _
  exact Q.induceBlock_admissible Z (Q.principal_height hd Z hZ)
    (Q.principal_compact_evaluation Z hZ).1 d.inductionDegree (Fin n → ℂ) c

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
