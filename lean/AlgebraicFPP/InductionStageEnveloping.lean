import AlgebraicFPP.InductionStageRestriction
import ClassicalFPP.RightInductionPBWAction

/-! Enveloping-algebra evaluation on compact multiplicities of reductive induction. -/
noncomputable section
open CategoryTheory TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open scoped TensorProduct Classical
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 2300000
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

open private ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation
  from ClassicalFPP.RightInductionPBWAction
open private ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation_apply
  from ClassicalFPP.RightInductionPBWAction
open private ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation_transpose
  from ClassicalFPP.RightInductionPBWAction
open private ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation_naturality
  from ClassicalFPP.RightInductionPBWAction
open private ClassicalFPP.ProperThetaStableParabolic.transpose_postcompose_inv
  from ClassicalFPP.RightInductionPBWAction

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

private theorem restrictedPBWEmbedding_atPoint (p : B →ₐ[ℂ] ℂ) (v : (E₀).V) :
    j (atPoint p (E₀).coaction v) = atPoint p (EnvelopingCoaction.comodule Q.ambientPair.adjoint Q.ambientPresentation.preservesBracket) (j v) := by
  let p₀ := p.comp (r).coordinate.toAlgHom
  have h₁ : atPoint p (E₀).coaction v = atPoint p₀ (E).coaction v :=
    restrictCompact_atPoint r E p v
  have h₂ : atPoint p (EnvelopingCoaction.comodule Q.ambientPair.adjoint Q.ambientPresentation.preservesBracket) (j v) =
      atPoint p₀ (EnvelopingCoaction.comodule P.adjoint R.preservesBracket) (j v) := by
    change LinearMap.tensorComponent p.toLinearMap
      (EnvelopingCoaction.algebraMap Q.ambientPair.adjoint Q.ambientPresentation.preservesBracket (j v)) = _
    rw [(r).enveloping_adjoint R.preservesBracket Q.ambientPresentation.preservesBracket,
      LinearMap.lTensor_def, LinearMap.tensorComponent_map, LinearMap.id_apply]
    rfl
  rw [h₁, h₂]
  exact envelopingPBWEmbedding_atPoint P R.preservesBracket hC dp d p₀ v

local notation "μ" => envelopingEvaluation R.preservesBracket hC E j
  (envelopingPBWEmbedding_action P R.preservesBracket hC dp d)
  (envelopingPBWEmbedding_atPoint P R.preservesBracket hC dp d)

local notation "ν" => envelopingEvaluation Q.ambientPresentation.preservesBracket hB E₀ j
  (envelopingPBWEmbedding_action P R.preservesBracket hC dp d)
  (Q.restrictedPBWEmbedding_atPoint d)

private theorem restrictCompact_envelopingEvaluation (X : Representations.{0} P) :
    (restrictCompactTensorIso r hC hB E).hom.app X ≫ (ν).app ((restrictCompactFunctor r).obj X) =
      (restrictCompactFunctor r).map ((μ).app X) := by
  apply hom_ext
  apply TensorProduct.ext'
  intro v t
  rfl

local notation "μᵛ" => transposeTensorEvaluation hC E μ
local notation "νᵛ" => transposeTensorEvaluation hB E₀ ν
local notation "eK" => restrictLieTensorDualIso P.tangentImage.incl ip hp hC E
local notation "eC" => zuckermanLieRestrictionCoefficientIso P.tangentImage r s rfl hB hp hq ip iq E
local notation "G" => tensorRight (finiteDualModule hB Eₖ₀) hB
local notation "Gₖ" => tensorRight (finiteDualModule hC Eₖ) hC

/-- The transpose of enveloping evaluation on the inducing
coefficient, after compact Lie restriction. -/
def cohomologicalCompactPBWCoefficient (X : Representations.{0} Q.ambientPair) :
    (ResM).obj X ⟶ (G).obj ((ResM).obj X) :=
  (ResM).map ((νᵛ).app X) ≫ (eC).hom.app X

set_option maxHeartbeats 1800000 in
/-- Compact multiplicity evaluation by a finite step of the actual
ambient enveloping algebra. -/
def compactHom_envelopingPBWAction (_Q : InductionStage P B)
    {T : Representations.{0} K} {X : Representations.{0} P} (f : T ⟶ (ResK).obj X) :
    tensorProduct T Eₖ hC ⟶ (ResK).obj X :=
  ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation P.tangentImage.incl ip hp hC E μ f

@[simp] theorem compactHom_envelopingPBWAction_apply
    {T : Representations.{0} K} {X : Representations.{0} P} (f : T ⟶ (ResK).obj X)
    (v : T.V) (a : (Eₖ).V) :
    linearMap (Q.compactHom_envelopingPBWAction d f) (v ⊗ₜ[ℂ] a) =
      (UniversalEnvelopingAlgebra.lift ℂ X.action) (j a) (linearMap f v) :=
  (ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation_apply P.tangentImage.incl ip hp hC E μ f v a).trans
    (envelopingEvaluation_apply R.preservesBracket hC E j
      (envelopingPBWEmbedding_action P R.preservesBracket hC dp d)
      (envelopingPBWEmbedding_atPoint P R.preservesBracket hC dp d)
      X (linearMap f v) a)

/-- Evaluation by ambient enveloping operators is natural in the
module on which those operators act. -/
theorem compactHom_envelopingPBWAction_postcompose
    {T : Representations.{0} K} {X Y : Representations.{0} P}
    (f : T ⟶ (ResK).obj X) (q : X ⟶ Y) :
    Q.compactHom_envelopingPBWAction d (f ≫ (ResK).map q) =
      Q.compactHom_envelopingPBWAction d f ≫ (ResK).map q :=
  ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation_naturality P.tangentImage.incl ip hp hC E μ f q

private theorem compactHom_envelopingPBWAction_transpose
    {T : Representations.{0} K} {X : Representations.{0} P} (f : T ⟶ (ResK).obj X) :
    (tensorRightHomIso hC T Eₖ).hom.app ((ResK).obj X)
      (Q.compactHom_envelopingPBWAction d f) =
    f ≫ (ResK).map ((μᵛ).app X) ≫ (eK).hom.app X :=
  ClassicalFPP.ProperThetaStableParabolic.restrictedTensorOperation_transpose P.tangentImage.incl ip hp hC E μ f

local notation "Γ" => zuckermanDerived R.preservesBracket Q.ambientPresentation.preservesBracket
  Q.compact.coordinate.toCoalgHom.toLinearMap
local notation "Γₖ" => zuckermanDerived hK hM Q.compact.coordinate.toCoalgHom.toLinearMap
local notation "eR" => Q.derivedCompactIso
local notation "Iₖ" => zuckermanLieRestrictionResolution P.tangentImage Q.ambientPresentation.preservesBracket hq iq dq

/-- The compact Lie comparison on derived Zuckerman induction carries
finite enveloping-operator evaluation to evaluation on the inducing
coefficient. -/
theorem zuckermanCompactLie_envelopingPBWAction
    (X : Representations.{0} Q.ambientPair) (I : CategoryTheory.InjectiveResolution X) (n : ℕ)
    (T : Representations.{0} K) (f : T ⟶ (ResK).obj ((Γ n).obj X)) :
    Q.compactHom_envelopingPBWAction d f ≫ (eR n).hom.app X =
      (tensorRightHomIso hC T Eₖ).inv.app ((Γₖ n).obj ((ResM).obj X))
        (f ≫ (eR n).hom.app X ≫ (Γₖ n).map (Q.cohomologicalCompactPBWCoefficient d X) ≫
          (zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hK hM ((ResM).obj X)
            (Iₖ X I) n).inv) := by
  let Z := (Γ n).obj X
  let W := (Γₖ n).obj ((ResM).obj X)
  let e := (eR n).hom.app X
  let p := zuckermanDerivedTensorDualIsoObj s hC hB Eₖ hK hM ((ResM).obj X) (Iₖ X I) n
  let m := (Γₖ n).map (Q.cohomologicalCompactPBWCoefficient d X)
  let b := Q.compactHom_envelopingPBWAction d f
  let u := tensorRightHomIso hC T Eₖ
  have hs : (ResK).map ((μᵛ).app Z) ≫ (eK).hom.app Z ≫ (Gₖ).map e ≫ p.hom = e ≫ m :=
    zuckermanDerivedLieRestriction_tensorEvaluation P.tangentImage r s rfl hC hB R.preservesBracket
      Q.ambientPresentation.preservesBracket hp hq ip iq dp dq hK hM E μ ν
      (Q.restrictCompact_envelopingEvaluation d) X I n
  have hb : (u.hom.app W).hom (b ≫ e) =
      (u.hom.app ((ResK).obj Z)).hom b ≫ (Gₖ).map e := by
    rw [tensorRightHomIso_hom_app, tensorRightHomIso_hom_app]
    exact (tensorDualAdjunction hC Eₖ).homEquiv_naturality_right b e
  have ha : (u.hom.app ((ResK).obj Z)).hom b =
      f ≫ (ResK).map ((μᵛ).app Z) ≫ (eK).hom.app Z :=
    Q.compactHom_envelopingPBWAction_transpose d f
  have ht := ClassicalFPP.ProperThetaStableParabolic.transpose_postcompose_inv (p := p) hs hb ha
  exact (u.app W).toLinearEquiv.injective
    (ht.trans ((u.app W).toLinearEquiv.apply_symm_apply (f ≫ e ≫ m ≫ p.inv)).symm)

end InductionStage

end ClassicalFPP
