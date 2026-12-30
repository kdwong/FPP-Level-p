import AlgebraicFPP.Symplectic.ChamberFrobeniusMap
import AlgebraicFPP.Symplectic.ChamberExchangeCompact
import AlgebraicFPP.Symplectic.ChamberCompactPermutations

/-! The negative lowest factor on an embedded exchange plane. -/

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
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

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

variable {δ : CompactType (quaternionicCompactProductCoordinateAlgebra (s + m) s)}
    {lowestNegativeType : CompactType (quaternionicCompactCoordinateAlgebra s)}
    {lowestNegativeCoordinates : (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin lowestNegativeType.dim → ℂ)}
    (hLowestNegativeCoordinates : ∀ (k : (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra (s + m) s) →ₐ[ℂ] ℂ)
      (u : Fin δ.dim → ℂ), lowestNegativeCoordinates (atPoint k δ.action u) =
        atPoint (k.comp (productCoordinateInr (quaternionicCompactCoordinateAlgebra (s + m))
          (quaternionicCompactCoordinateAlgebra s)).toAlgHom) lowestNegativeType.action
            (lowestNegativeCoordinates u))

local notation "lowestNegativeSymplectic" =>
  (quaternionicCompactSymplecticRepresentation s lowestNegativeType.action)
local notation "lowestNegativeQuarterTurn" => (symplecticSignConjugatingElement (Fin s))

abbrev chamberLowestVector (a : QuaternionicOrdinaryChamber s) :
    (Fin lowestNegativeType.dim → ℂ) →ₗ[ℂ] (Fin δ.dim → ℂ) :=
  ((pointRepresentation δ.action) ((chamberCompactReordering m) a)).comp
    (lowestNegativeCoordinates.symm.toLinearMap.comp
      (lowestNegativeSymplectic lowestNegativeQuarterTurn))

local notation "v₀" => chamberLowestVector (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates)
include hLowestNegativeCoordinates

theorem hChamberLowestVectorCoordinates (a : QuaternionicOrdinaryChamber s)
    (v : Fin lowestNegativeType.dim → ℂ) :
    lowestNegativeCoordinates ((v₀) a v) =
      lowestNegativeSymplectic (endQuaternionSymplecticHom s (chamberNegativeElement a))
        (lowestNegativeSymplectic lowestNegativeQuarterTurn v) := by
  have h := (hComplexMatrixPoint
    (endQuaternionSymplecticHom (s + m) (chamberPositiveElement m a))
    (endQuaternionSymplecticHom s (chamberNegativeElement a))).symm
  change (chamberCompactReordering m) a = _ at h
  change lowestNegativeCoordinates ((pointRepresentation δ.action) ((chamberCompactReordering m) a)
    (lowestNegativeCoordinates.symm (lowestNegativeSymplectic lowestNegativeQuarterTurn v))) = _
  rw [h, hLowestNegativeSymplecticCoordinates (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates, LinearEquiv.apply_symm_apply]

theorem hExchangeChamberLowestAction (a : QuaternionicOrdinaryChamber s) (e : Fin 2 ↪ Fin s)
    (π : Equiv.Perm (Fin 2)) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    let b := (π.toEmbedding.trans e).trans a.1.symm.toEmbedding
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (X : exchangeLie) (v : Fin lowestNegativeType.dim → ℂ),
      (chamberFamily t.val a).action (exchangeAmbientLieHom s m e (symplecticCoordinateLieEquiv π X).val)
        (f ((v₀) a v)) =
      f ((v₀) a
        (quaternionicCompactMatrixAction s lowestNegativeType.action (exchangePlaneLeviLieHom b (X, 0)) v)) := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro b f X v
  let X₀ := symplecticCoordinateLieEquiv π X
  let D := exchangeAmbientCompactTangent s m e X₀
  let A := quaternionicCompactProductDefiningLieEquiv (s + m) s D
  let Y := (symplecticCoordinateLieEquiv a.1).symm A.2
  let d := quaternionicCompactMatrixAction s lowestNegativeType.action
  let Q := lowestNegativeSymplectic lowestNegativeQuarterTurn
  let G := lowestNegativeSymplectic (endQuaternionSymplecticHom s (chamberNegativeElement a))
  have hY : exchangeSignLieEquiv (Fin s) Y = exchangePlaneLeviLieHom b (X, 0) :=
    congrArg Prod.snd (hExchangeChamberCompact_original (m := m) a e π X)
  have hG : d A.2 (G (Q v)) = G (d Y (Q v)) := by
    have h := hNativePermutationCovariance lowestNegativeType.action a.1 Y (Q v)
    dsimp only [Y] at h
    rw [LieEquiv.apply_symm_apply] at h
    exact h
  have hQ : d Y (Q v) = Q (d (exchangePlaneLeviLieHom b (X, 0)) v) := by
    have h := hQuarterTurnCompactCovariance lowestNegativeType.action Y v
    rw [hY] at h
    exact h
  have hd : TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates D)
      ((v₀) a v) =
        (v₀) a (d (exchangePlaneLeviLieHom b (X, 0)) v) := by
    apply lowestNegativeCoordinates.injective
    have h₁ := hLowestNegativeDifferential (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
    have h₂ := hChamberLowestVectorCoordinates (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
    rw [h₁,h₂,h₂]
    exact hG.trans (congrArg G hQ)
  exact (exchangeAmbientCompactMap_intertwines s m e (chamberFamily t.val a) f X₀
    ((v₀) a v)).trans (congrArg f hd)

end ClassicalFPP.SectionFive.Chamber
