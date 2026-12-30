import AlgebraicFPP.InductionStageScalarRepresentative

/-! Naturality of the compact comparison for a return through any intermediate type. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 3200000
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
local notation:max "Eᶜ" n:arg => ⋀[ℂ]^n Q.compactDirections
local notation:max "Bᶜ" T:arg => corestrictRationalComodule Q.compact.coordinate.toCoalgHom (T).coaction
local notation:max "eᶜ" X:arg T:arg => LieCochain.relativePairCochainHomEquiv
  H M L hM hi hB hinc hder ((Gᵀ T).obj ((ResM).obj X))

theorem compactCross_return
    (X : Representations.{0} Q.ambientPair) (n : ℕ)
    (T T' : Representations.{0} K) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ tensorProduct T Eₖ hC) (a : T ⟶ tensorProduct T' Eₖ hC)
    (f : T ⟶ (ResK).obj ((Q.derived n).obj X))
    (z : (Q.compactCoefficientComplex T X).X n) (hz : Q.ScalarRepresentative X n T f z)
    (c : ℂ) (hc : a ≫ Act (b ≫ Act f) = c • f)
    (w : Eᶜ n) :
    let u := ((eᶜ X T n).symm z) w
    linearMap (Φ X T' ≫ Ψ X a) (linearMap (Φ X T ≫ Ψ X b) u) = c • u := by
  let l : Q.compactCoefficientComplex T X ⟶ Q.compactCoefficientComplex T' X :=
    (Co).map (Φ X T ≫ Ψ X b)
  let t : Q.compactCoefficientComplex T' X ⟶ Q.compactCoefficientComplex T X :=
    (Co).map (Φ X T' ≫ Ψ X a)
  have he : (CoH n).map (Φ X T' ≫ Ψ X a) ((CoH n).map (Φ X T ≫ Ψ X b)
      ((Q.compactHomIso T X n).hom f)) = c • (Q.compactHomIso T X n).hom f := by
    rw [← Q.compactHom_envelopingCrossAction d X n T T' b f,
      ← Q.compactHom_envelopingCrossAction d X n T' T a (b ≫ Act f),hc,map_smul]
  exact LieCochain.relative_return_eval H M L hM hi hB hinc hder hL
    (Φ X T ≫ Ψ X b) (Φ X T' ≫ Ψ X a) n z c (hz l t c he) w

end InductionStage

end ClassicalFPP
