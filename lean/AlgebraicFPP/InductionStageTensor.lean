import AlgebraicFPP.InductionStageRelative
import AlgebraicFPP.CompactTensorVia

/-! Transport of finite tensor operators through the relative cohomology isomorphism. -/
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

open private ClassicalFPP.ProperThetaStableParabolic.evaluate_precomposition
  from ClassicalFPP.RightInductionCrossCompactAction

local instance rightCompactAdjointProductFinite (T D : Representations.{0} (K))
    [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ D.V] :
    FiniteDimensional ℂ (tensorProduct T D hC).V :=
  inferInstanceAs (FiniteDimensional ℂ (T.V ⊗[ℂ] D.V))

set_option maxHeartbeats 675000 in
set_option diagnostics true in
set_option diagnostics.threshold 3000 in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- Transport of a finite tensor coefficient from derived induction to relative
cohomology. The hypothesis identifies its transpose after compact restriction
for every injective resolution of the inducing module. -/
theorem compactHom_tensorEvaluation
    (Z : Representations.{0} Q.ambientPair) (n : ℕ)
    (T D : Representations.{0} (K)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ D.V]
    (f : T ⟶ (ResK).obj ((Q.derived n).obj Z))
    (op : tensorProduct T D hC ⟶ (ResK).obj ((Q.derived n).obj Z))
    (a : (ResM).obj Z ⟶
      (Gᵀ D).obj ((ResM).obj Z))
    (hact : ∀ I : CategoryTheory.InjectiveResolution Z,
      let V := (ResM).obj Z
      let Γ := zuckermanDerived (hK) (hM) Q.compact.coordinate.toCoalgHom.toLinearMap n
      let e := (Q.derivedCompactIso n).hom.app Z
      let I₀ := zuckermanLieRestrictionResolution P.tangentImage Q.ambientPresentation.preservesBracket
        hq iq dq Z I
      op ≫ e = (tensorRightHomIso hC T D).inv.app (Γ.obj V)
        (f ≫ e ≫ Γ.map a ≫
          (zuckermanDerivedTensorDualIsoObj (s) hC hB D (hK) (hM) V I₀ n).inv)) :
    let V := (ResM).obj Z
    let φ := (Gᵀ T).map a ≫ (restrictCompactTensorDualCompIso (s) hC hB T D).hom.app V
    (Q.compactHomIso (tensorProduct T D hC) Z n).hom op =
      (CoH n).map φ ((Q.compactHomIso T Z n).hom f) := by
  letI : EnoughInjectives (Representations.{0} Q.ambientPair) :=
    enoughInjectives Q.ambientPresentation.preservesBracket
  letI : EnoughInjectives (Representations.{0} M) := enoughInjectives (hM)
  let X : Representations.{0} Q.ambientPair := Z
  let V : Representations.{0} M := (ResM).obj X
  let I := CategoryTheory.InjectiveResolution.of X
  let I₀ : CategoryTheory.InjectiveResolution V := zuckermanLieRestrictionResolution P.tangentImage Q.ambientPresentation.preservesBracket
    hq iq dq X I
  let J := CategoryTheory.InjectiveResolution.of V
  exact LieCochain.zuckermanCompactHom_tensor_via
    (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL) Q.ambientPresentation.linearReductivity
    (s) hC T D (hK) P.inclusion.surjective_rangeRestrict R.linearReductivity
    V a I₀ J n (Z := (ResK).obj ((Q.derived n).obj Z))
    ((Q.derivedCompactIso n).app Z)
    (Q.compactMultiplicityCohomologyIso T Z n)
    (Q.compactMultiplicityCohomologyIso (tensorProduct T D hC) Z n)
    rfl rfl f op (hact I)

set_option backward.isDefEq.respectTransparency false in
theorem compactRelativeCohomology_precomp
    (Z : Representations.{0} Q.ambientPair) (n : ℕ)
    (T T' : Representations.{0} (K)) [FiniteDimensional ℂ T.V] [FiniteDimensional ℂ T'.V]
    (b : T' ⟶ T) (f : T ⟶ (ResK).obj ((Q.derived n).obj Z)) :
    let V := (ResM).obj Z
    let ψ := tensorRightFactorMap hB V
      (finiteDualModuleMap hB ((restrictCompactFunctor (s)).map b))
    (Q.compactHomIso T' Z n).hom (b ≫ f) =
      (CoH n).map ψ ((Q.compactHomIso T Z n).hom f) := by
  intro V ψ
  letI : EnoughInjectives (Representations.{0} M) := enoughInjectives (hM)
  let J := CategoryTheory.InjectiveResolution.of V
  have hb := LieCochain.zuckermanCompactHomIsoRelativeCohomology_precomp
    (H) (M) (L) (hM) (hi) hB (hinc) (hder) (hL) Q.ambientPresentation.linearReductivity (s) (hK)
    P.inclusion.surjective_rangeRestrict R.linearReductivity T' V J b n
  exact ClassicalFPP.ProperThetaStableParabolic.evaluate_precomposition b ((Q.derivedCompactIso n).app Z)
    (Q.compactMultiplicityCohomologyIso T Z n)
    (Q.compactMultiplicityCohomologyIso T' Z n)
    ((CoH n).map ψ) hb f

end InductionStage

end ClassicalFPP
