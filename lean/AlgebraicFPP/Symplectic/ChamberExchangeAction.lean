import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberFrobeniusMap
import AlgebraicFPP.Symplectic.ChamberExchangeCompact
import AlgebraicFPP.Symplectic.ChamberCompactPermutations
import AlgebraicFPP.Symplectic.ChamberTensorTangent

/-! The ambient exchange action on the positive and negative tensor factors. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {s m : ℕ}
local notation "R[" r "]" => quaternionicCompactCoordinateAlgebra r
local notation "globalCoordinates" => ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "Ray" => Set.Ici (0 : ℝ)

set_option allowUnsafeReducibility true in
attribute [local reducible] quaternionicChamberDegrees
variable {lam : Weight s}

private local instance chamberLocalTensorGroup (degrees : Weight s) :
    AddCommGroup (⨂[ℂ] j : Fin s, Sym[ℂ]^(degrees j) (ℂ × ℂ)) :=
  Module.addCommMonoidToAddCommGroup ℂ

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
local notation "regPrm" => quaternionicResidualRegularParameters s
local notation "B₀" => quaternionicResidualOrdinaryCompactCoordinates s m regPrm
private local instance : CommRing B₀ := inferInstance
private local instance : Algebra ℂ B₀ := inferInstance
private local instance : Module ℂ B₀ := Algebra.toModule
private local instance : HopfAlgebra ℂ B₀ := inferInstance
private local instance : (quaternionicResidualOrdinaryLeviPair s m regPrm).Presentation :=
  quaternionicResidualOrdinaryLeviPresentation s m regPrm


attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation


private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))

variable (F : QuaternionicDeformationParameters s m lam) (t : Set.Ici (0 : ℝ))
local notation "chamberFamily" => quaternionicChamberStandardFamily s m lam F.exponentsAt

variable (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra (s + m)))
    (detectingNegative : CompactType (quaternionicCompactCoordinateAlgebra s))
    (τ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s))
    (hprod : SectionFour.IsRationalProductCompactType detectingPositive detectingNegative τ)

private theorem exchangeTensorTangent (a : QuaternionicOrdinaryChamber s)
    (e : Fin 2 ↪ Fin s) (π : Equiv.Perm (Fin 2)) (X : exchangeLie)
    (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)) :
    letI := τ.action
    let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
    TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates
        (exchangeAmbientCompactTangent s m e (symplecticCoordinateLieEquiv π X)))
      (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a w) =
      chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a
        (detectingTensorAction detectingPositive detectingNegative
          (exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0),
           exchangePlaneLeviLieHom b (X, 0)) w) := by
  let := τ.action
  intro b
  let D := exchangeAmbientCompactTangent s m e (symplecticCoordinateLieEquiv π X)
  have hpair : chamberPullbackCompact m a (quaternionicCompactProductDefiningLieEquiv (s + m) s D) =
      (exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0),
       exchangePlaneLeviLieHom b (X, 0)) :=
    hExchangeChamberCompact_original (m := m) a e π X
  exact (hChamberTensorTangent detectingPositive detectingNegative τ hprod a D w).trans
    (congrArg (fun B ↦ chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a
      (detectingTensorAction detectingPositive detectingNegative B w)) hpair)

private theorem exchangeTensorAction_for_representation
    (S : Representations.{0} (originalQuaternionicSymplecticCartanPair (s + m) s).pairCoordinates)
    (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
    (π : Equiv.Perm (Fin 2)) :
    letI := τ.action
    letI := S.coaction
    let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin τ.dim → ℂ) S.V)
      (X : exchangeLie) (w : (Fin detectingPositive.dim → ℂ) ⊗[ℂ] (Fin detectingNegative.dim → ℂ)),
      S.action (exchangeAmbientLieHom s m e (symplecticCoordinateLieEquiv π X).val)
          (f ((chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod) a w)) =
        f ((chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod) a ((detectingTensorAction detectingPositive detectingNegative)
          ((exchangePlaneLeviLieHom (b.trans (Fin.castAddEmb m)) (X, 0),
        exchangePlaneLeviLieHom b (X, 0))) w)) := by
  let := τ.action
  let := S.coaction
  intro b f X w
  exact (exchangeAmbientCompactMap_intertwines s m e S f (symplecticCoordinateLieEquiv π X)
    (chamberUntwistedTensorVector detectingPositive detectingNegative τ hprod a w)).trans
      (congrArg f (exchangeTensorTangent detectingPositive detectingNegative τ hprod a e π X w))

abbrev hExchangeChamberTensorAction (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
    (π : Equiv.Perm (Fin 2)) :=
  exchangeTensorAction_for_representation detectingPositive detectingNegative τ hprod
    (chamberFamily t.val a) a e π

end ClassicalFPP.SectionFive.Chamber
