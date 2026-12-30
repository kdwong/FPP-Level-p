import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberFrobeniusMap
import ClassicalFPP.SectionFiveQuaternionicLocalFrobeniusRestriction

/-! Untwisting the compact coefficient and differentiating on each quaternionic line. -/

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

abbrev lowestUntwistedFrobenius (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V →
      (Fin lowestNegativeType.dim → ℂ) →ₗ[ℂ]
        (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
  fun f ↦ ((compactChamberFrobeniusMap F t) δ a f).comp
    (lowestNegativeCoordinates.symm.toLinearMap.comp
      (lowestNegativeSymplectic lowestNegativeQuarterTurn))

include hLowestNegativeCoordinates

theorem hLowestUntwistedFrobeniusProduct (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (q : Fin s → Matrix.symplecticGroup (Fin 1) ℂ) (v : Fin lowestNegativeType.dim → ℂ),
      lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f
          (lowestNegativeSymplectic (symplecticLineProduct (Fin s) ℂ q) v) =
        PiTensorProduct.map (fun j ↦ symmetricPowerLinearMap
          (symplecticLinePairAction (q j).val) (lam j)) (lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f v) := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro f q v
  let L := symplecticLineProduct (Fin s) ℂ q
  let Q := lowestNegativeQuarterTurn
  let L' := symplecticSignConjugation (Fin s) ℂ L
  have hss : symplecticSignConjugation (Fin s) ℂ L' = L :=
    (symplecticSignConjugation (Fin s) ℂ).symm_apply_apply L
  have hQ : Q * L = L' * Q := by
    simpa only [hss] using symplecticSignConjugatingElement_mul (Fin s) L'
  let ρ := lowestNegativeSymplectic
  have hturn : lowestNegativeSymplectic Q (lowestNegativeSymplectic L v) =
      lowestNegativeSymplectic L' (lowestNegativeSymplectic Q v) := by
    calc
      _ = lowestNegativeSymplectic (Q * L) v :=
        (LinearMap.congr_fun (ρ.map_mul Q L) v).symm
      _ = lowestNegativeSymplectic (L' * Q) v := congrArg (fun k ↦ lowestNegativeSymplectic k v) hQ
      _ = _ := LinearMap.congr_fun (ρ.map_mul L' Q) v
  have hsource : lowestNegativeCoordinates.symm
        (lowestNegativeSymplectic L' (lowestNegativeSymplectic Q v)) =
      (pointRepresentation δ.action) ((complexMatrixPoint s m) (1, L'))
        (lowestNegativeCoordinates.symm (lowestNegativeSymplectic Q v)) := by
    apply lowestNegativeCoordinates.injective
    rw [lowestNegativeCoordinates.apply_symm_apply, hLowestNegativeSymplecticCoordinates (s := s) (m := m) (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates,
      lowestNegativeCoordinates.apply_symm_apply]
  change (compactChamberFrobeniusMap F t) δ a f
      (lowestNegativeCoordinates.symm (lowestNegativeSymplectic Q (lowestNegativeSymplectic L v))) = _
  rw [hturn, hsource]
  exact hLowestChamberFrobeniusNegativeProduct F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates a f q
    (lowestNegativeCoordinates.symm (lowestNegativeSymplectic Q v))

theorem hLowestUntwistedFrobeniusLineColinear
    (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (i : Fin s),
      ((lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f).rTensor
          (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1)).comp
          (corestrictRationalComodule (quaternionicCompactLineRestriction s i).toCoalgHom
            lowestNegativeType.action).coact =
        (quaternionicSymmetricTensorFactorComodule lam i).coact.comp
          (lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f) := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro f i
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
  let r := quaternionicCompactLineRestriction s i
  let c := corestrictRationalComodule (C := ℂ ⊗[ℝ] R[s]) (D := B)
    r.toCoalgHom lowestNegativeType.action
  let Φ := lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f
  refine colinear_of_algebraicPoints (quaternionicCompactAlgebraicPointsSeparate 1)
    (c := c) (d := quaternionicSymmetricTensorFactorComodule lam i) Φ ?_
  intro p v
  let g := quaternionicCompactSymplecticPointEquiv 1 (WithConv.toConv p)
  have hp : quaternionicCompactComplexEval 1 g = p := by
    have he := (quaternionicCompactSymplecticPointEquiv 1).symm_apply_apply (WithConv.toConv p)
    rw [quaternionicCompactSymplecticPointEquiv_symm] at he
    exact congrArg WithConv.ofConv he
  rw [← hp]
  have hs : atPoint (quaternionicCompactComplexEval 1 g) c v =
      lowestNegativeSymplectic (symplecticLineInclusion (Fin s) ℂ i g) v := by
    have h := SectionFour.pairCoordinate_corestrict_atPoint r lowestNegativeType.action
      (quaternionicCompactComplexEval 1 g) v
    rw [quaternionicCompactLineRestriction_toAlgHom, quaternionicCompactLineCoordinate_point] at h
    rw [hp] at h ⊢
    exact h.trans (quaternionicCompactSymplecticRepresentation_apply s lowestNegativeType.action
      (symplecticLineInclusion (Fin s) ℂ i g) v).symm
  have hΦ := hLowestUntwistedFrobeniusProduct F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates a f (Pi.mulSingle i g) v
  change Φ (lowestNegativeSymplectic (symplecticLineInclusion (Fin s) ℂ i g) v) = _ at hΦ
  exact (congrArg Φ hs).trans
    (hΦ.trans (quaternionicSymmetricTensorFactor_at_symplectic_point lam i g (Φ v)).symm)

theorem hLowestUntwistedFrobeniusLineDifferential
    (a : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a).coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ) (chamberFamily t.val a).V)
      (i : Fin s) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
      (v : Fin lowestNegativeType.dim → ℂ),
      lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f
          (quaternionicCompactMatrixAction s lowestNegativeType.action (minusculeLineLieHom i X) v) =
        quaternionicSymmetricTensorFactorLieAction lam i X (lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f v) := by
  letI := δ.action
  letI := (chamberFamily t.val a).coaction
  intro f i X v
  let B := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra 1
  let r := quaternionicCompactLineRestriction s i
  letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] R[s]) (D := B) r.toCoalgHom lowestNegativeType.action
  letI := quaternionicSymmetricTensorFactorComodule lam i
  let Φ : TauCeti.Comodule.Hom ℂ B (Fin lowestNegativeType.dim → ℂ)
      (⨂[ℂ] j : Fin s, Sym[ℂ]^(lam j) (ℂ × ℂ)) :=
    { lowestUntwistedFrobenius F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) a f with
      map_coact := hLowestUntwistedFrobeniusLineColinear F t (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates a f i }
  have hD : coordinateTangentMap r (quaternionicCompactLineTangentHom X) =
      (quaternionicCompactDefiningLieEquiv s).symm (minusculeLineLieHom i X) := by
    let E := quaternionicCompactDefiningLieEquiv s
    exact (E.symm_apply_apply _).symm.trans
      (congrArg E.symm (quaternionicCompactLineRestriction_tangent s i X))
  have hc := corestrict_coactComponent (C := ℂ ⊗[ℝ] R[s]) (D := B)
    r.toCoalgHom lowestNegativeType.action (tangentFunctional B (quaternionicCompactLineTangentHom X)) v
  have ht := coordinateTangentMap_functional (A := ℂ ⊗[ℝ] R[s]) (B := B)
    r (quaternionicCompactLineTangentHom X)
  have hs := hc.trans (congrArg (fun l : (ℂ ⊗[ℝ] R[s]) →ₗ[ℂ] ℂ ↦
    LinearMap.tensorComponent l (lowestNegativeType.action.coact v))
    (ht.symm.trans (congrArg (tangentFunctional (ℂ ⊗[ℝ] R[s])) hD)))
  have hn := differential_natural (quaternionicCompactLineTangentHom X) Φ v
  change quaternionicSymmetricTensorFactorLieAction lam i X (Φ v) =
    Φ (TauCeti.Comodule.coactComponent
      (tangentFunctional B (quaternionicCompactLineTangentHom X)) v) at hn
  exact (congrArg Φ.toLinearMap hs).symm.trans hn.symm

end ClassicalFPP.SectionFive.Chamber
