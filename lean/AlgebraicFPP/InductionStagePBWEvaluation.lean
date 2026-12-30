import AlgebraicFPP.InductionStageCrossAction

/-! Explicit compact tensor actions on relative coefficients. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 4600
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open Representations RationalComodule RationalInduction
namespace InductionStage
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
  [FiniteDimensional ℂ g] (Q : InductionStage P B)

local notation "hC" => R.separates
local notation "hB" => Q.ambientPresentation.separates
local notation "K" => P.tangentImagePair R.separates R.conjugate_inclusion
local notation "r" => Q.compact
local notation "M" => Q.restrictedCompactPair
local notation "s" => Q.compactLieRestriction
local notation "hK" => (P.tangentImagePresentation R.separates R.conjugate_inclusion).preservesBracket
local notation "hM" => Q.restrictedCompactPresentation.preservesBracket
local notation "hp" => P.tangentImagePair_adjoint hC R.conjugate_inclusion
local notation "hq" => P.tangentImagePair_restrict_adjoint hC R.conjugate_inclusion Q.compact
local notation "ip" => P.tangentImagePair_inclusion hC R.conjugate_inclusion
local notation "iq" => P.tangentImagePair_restrict_inclusion hC R.conjugate_inclusion Q.compact
local notation "dp" => R.adjoint_differential
local notation "dq" => Q.ambientPresentation.adjoint_differential
local notation "ResK" => P.compactRestrictionFunctor
local notation "ResM" => Q.restrictAmbientToCompact
local notation "H" => (M).tangentImage
local notation "L" => (M).tangentImagePair hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hi" => (M).tangentImagePair_adjoint hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hinc" => (M).tangentImagePair_inclusion hB Q.restrictedCompactPresentation.conjugate_inclusion
local notation "hder" => Q.restrictedCompactPresentation.adjoint_differential
local notation "hL" => (M).inclusion.surjective_rangeRestrict
local notation "Co" => LieCochain.relativePairCoefficientCochainFunctor
  (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL)
local notation:max "CoH" n:arg => (Co) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n
local notation:max "Gᵀ" T:arg => tensorRight (finiteDualModule hB (restrictCompact s T)) hB

attribute [local instance] finiteDimensional_restrictCompact finiteDimensional_restrictCompactFunctor_obj

variable (d : ℕ)
local notation "E" => envelopingPBWPair P R.preservesBracket hC dp d
local notation "E₀" => restrictCompact r E
local notation "Eₖ" => (ResK).obj E
local notation "Eₖ₀" => restrictCompact s Eₖ
local notation "j" => envelopingPBWEmbedding P R.preservesBracket hC dp d

local instance : FiniteDimensional ℂ (E).V :=
  envelopingPBWPair_finite P R.preservesBracket hC dp d
local instance : FiniteDimensional ℂ (E₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ).V := inferInstanceAs (FiniteDimensional ℂ (E).V)
local instance : FiniteDimensional ℂ (Eₖ₀).V := inferInstanceAs (FiniteDimensional ℂ (E).V)

local notation:max "Act" f:arg => Q.compactHom_envelopingPBWAction d f
local notation:max "Φ" Z:arg T:arg => (Gᵀ T).map (Q.cohomologicalCompactPBWCoefficient d Z) ≫
  (restrictCompactTensorDualCompIso s hC hB T Eₖ).hom.app ((ResM).obj Z)
local notation:max "Ψ" Z:arg b:arg => tensorRightFactorMap hB ((ResM).obj Z)
  (finiteDualModuleMap hB ((restrictCompactFunctor s).map b))

local notation:max "T₀" T:arg => restrictCompact s T
local notation:max "ρ" X:arg => (UniversalEnvelopingAlgebra.lift ℂ (X).action).toLinearMap.comp j
local instance (T : Representations.{0} K) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T Eₖ hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (Eₖ).V))

open private ClassicalFPP.InductionStage.restrictedPBWEmbedding_atPoint
  from AlgebraicFPP.InductionStageEnveloping

/-- Pairing the transposed action with a finite enveloping coefficient
recovers its action before the change of compact group. -/
theorem compactPBWCoefficient_eval
    (X : Representations.{0} Q.ambientPair) (v : X.V) (x : (Eₖ).V) :
    tensorDualEval hB Eₖ₀ ((ResM).obj X)
        (linearMap (Q.cohomologicalCompactPBWCoefficient d X) v) x =
      (ρ X) x v := by
  let a := envelopingEvaluation Q.ambientPresentation.preservesBracket hB E₀ j
    (envelopingPBWEmbedding_action P R.preservesBracket hC dp d)
    (ClassicalFPP.InductionStage.restrictedPBWEmbedding_atPoint Q d)
  let f := (transposeTensorEvaluation hB E₀ a).app X
  refine (zuckermanLieRestrictionCoefficient_eval P.tangentImage r s rfl hB hp hq ip iq E X
    (linearMap f v) x).trans ?_
  exact (transposeTensorEvaluation_apply hB E₀ a X v x).trans
    (envelopingEvaluation_apply Q.ambientPresentation.preservesBracket hB E₀ j
      (envelopingPBWEmbedding_action P R.preservesBracket hC dp d)
      (ClassicalFPP.InductionStage.restrictedPBWEmbedding_atPoint Q d) X v x)

/-- For a compact tensor operator the value on the coefficient is the
linear extension of $v\otimes x\mapsto x\cdot v$. -/
theorem compactPBWCrossCoefficient_eval
    (X : Representations.{0} Q.ambientPair)
    (T T' : Representations.{0} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC)
    (z : ((Gᵀ T).obj ((ResM).obj X)).V) (v' : T'.V) :
    tensorDualEval hB (T₀ T') ((ResM).obj X)
        (linearMap (Φ X T ≫ Ψ X b) z) v' =
      TensorProduct.lift
        (LinearMap.flip (ρ X) ∘ₗ tensorDualEval hB (T₀ T) ((ResM).obj X) z)
        (linearMap b v') :=
  compactCrossTensorEvaluation hC hB s T Eₖ ((ResM).obj X)
    (Q.cohomologicalCompactPBWCoefficient d X) (ρ X)
    (Q.compactPBWCoefficient_eval d X) b z v'

end InductionStage

end ClassicalFPP
