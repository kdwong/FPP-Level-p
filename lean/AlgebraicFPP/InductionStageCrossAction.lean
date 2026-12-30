import AlgebraicFPP.InductionStageTensor
import AlgebraicFPP.InductionStageEnveloping

/-! Cohomological evaluation of the enveloping-algebra action between compact types. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1500000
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

local instance (T : Representations.{0} K) [FiniteDimensional ℂ T.V] :
    FiniteDimensional ℂ (tensorProduct T Eₖ hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] (Eₖ).V))

set_option backward.isDefEq.respectTransparency false in
/-- The relative cohomology comparison commutes with evaluation by a
finite step of the ambient enveloping algebra. -/
theorem compactHomIso_envelopingPBWAction
    (Z : Representations.{0} Q.ambientPair) (n : ℕ)
    (T : Representations.{0} K) [FiniteDimensional ℂ T.V]
    (f : T ⟶ (ResK).obj ((Q.derived n).obj Z)) :
    (Q.compactHomIso (tensorProduct T Eₖ hC) Z n).hom (Act f) =
      (CoH n).map (Φ Z T) ((Q.compactHomIso T Z n).hom f) := by
  exact Q.compactHom_tensorEvaluation Z n T Eₖ
    f (Act f) (Q.cohomologicalCompactPBWCoefficient d Z)
    (fun I ↦ Q.zuckermanCompactLie_envelopingPBWAction d Z I n T f)

set_option maxHeartbeats 1550000 in
set_option backward.isDefEq.respectTransparency false in
/-- The coefficient formula for an operator on multiplicities is preserved
by precomposition with a compact intertwiner. -/
private theorem compactHom_precompose_evaluation
    (Z : Representations.{0} Q.ambientPair) (n : ℕ)
    (T T' S : Representations.{0} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    [FiniteDimensional ℂ S.V] (b : T' ⟶ S)
    (f : T ⟶ (ResK).obj ((Q.derived n).obj Z))
    (g : S ⟶ (ResK).obj ((Q.derived n).obj Z))
    (φ : (Gᵀ T).obj ((ResM).obj Z) ⟶ (Gᵀ S).obj ((ResM).obj Z))
    (ha : (Q.compactHomIso S Z n).hom g = (CoH n).map φ ((Q.compactHomIso T Z n).hom f)) :
    (Q.compactHomIso T' Z n).hom (b ≫ g) =
      (CoH n).map (φ ≫ Ψ Z b) ((Q.compactHomIso T Z n).hom f) := by
  let ψ := Ψ Z b
  have h := Q.compactRelativeCohomology_precomp Z n S T' b g
  let V := (CoH n).obj ((Gᵀ T).obj ((ResM).obj Z))
  let V' := (CoH n).obj ((Gᵀ T').obj ((ResM).obj Z))
  let x : V := (Q.compactHomIso T Z n).hom f
  have he : (CoH n).map ψ ((CoH n).map φ x) = (CoH n).map (φ ≫ ψ) x :=
    congrArg (fun k : V ⟶ V' ↦ k x) ((CoH n).map_comp φ ψ).symm
  exact h.trans ((congrArg ((CoH n).map ψ) ha).trans he)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compact intertwiner into the tensor product with a finite PBW
coefficient transfers all of its operators between compact multiplicity spaces. -/
theorem compactHom_envelopingCrossAction
    (Z : Representations.{0} Q.ambientPair) (n : ℕ)
    (T T' : Representations.{0} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC) (f : T ⟶ (ResK).obj ((Q.derived n).obj Z)) :
    (Q.compactHomIso T' Z n).hom (b ≫ Act f) =
      (CoH n).map (Φ Z T ≫ Ψ Z b) ((Q.compactHomIso T Z n).hom f) := by
  exact Q.compactHom_precompose_evaluation Z n T T'
    (tensorProduct T Eₖ hC) b f (Act f) (Φ Z T)
    (Q.compactHomIso_envelopingPBWAction d Z n T f)

end InductionStage

end ClassicalFPP
