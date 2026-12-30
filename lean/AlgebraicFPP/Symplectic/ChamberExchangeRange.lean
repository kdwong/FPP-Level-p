import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ChamberExchangeReordering
import AlgebraicFPP.Symplectic.ChamberExchangeLowest
import AlgebraicFPP.Symplectic.ChamberPlaneRestriction
import ClassicalFPP.CompactTypeDescent

/-! The relative compact representative preserves the image of an exchange submodule of the lowest type. -/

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


include hLowestNegativeCoordinates

theorem hExchangeLowestRangeReordering (a₁ a₂ : QuaternionicOrdinaryChamber s) :
    letI := δ.action
    letI := (chamberFamily t.val a₁).coaction
    ∀ (lowestMap : TauCeti.Comodule.Hom ℂ globalCoordinates (Fin δ.dim → ℂ)
        (chamberFamily t.val a₁).V) (_ : lowestMap ≠ 0)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : Fin 2 ↪ Fin s)
    (he : a₂ = quaternionicExchangeChamber s e (a₁))
    (ρ : exchangeLie →ₗ⁅ℂ⁆ Module.End ℂ V)
    (j : V →ₗ[ℂ] (Fin δ.dim → ℂ))
    (hj : ∀ X v, lowestMap (j (ρ X v)) = (chamberFamily t.val (a₁)).action
      (exchangeAmbientLieHom s m e X.val) (lowestMap (j v))),
    ∀ v, ∃ w, (pointRepresentation δ.action)
      ((chamberCompactReordering m) (a₁) *
        ((chamberCompactReordering m) (a₂))⁻¹) (j w) = j v := by
  letI := δ.action
  letI := (chamberFamily t.val a₁).coaction
  intro lowestMap hLowestMap V _ _ e he ρ j hj
  have hLowestNegativeDifferential := Chamber.hLowestNegativeDifferential
    (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
  have hLowestNegativeSymplecticCoordinates := Chamber.hLowestNegativeSymplecticCoordinates
    (δ := δ) (lowestNegativeType := lowestNegativeType) (lowestNegativeCoordinates := lowestNegativeCoordinates) hLowestNegativeCoordinates
  let a := a₁
  let κ := (chamberCompactReordering m) a * ((chamberCompactReordering m) (a₂))⁻¹
  let g₂ := endQuaternionSymplecticHom 2 (endQuaternionPermutation (Equiv.swap (0 : Fin 2) 1))
  let P := endQuaternionSymplecticHom s (endQuaternionPermutation (Equiv.swap (e 0) (e 1)))
  let Q := lowestNegativeSymplectic lowestNegativeQuarterTurn
  let F₀ := Q.comp (lowestNegativeCoordinates.toLinearMap.comp j)
  have hLowestInj : Function.Injective lowestMap :=
    simple_hom_injective δ.action (chamberFamily t.val a).coaction δ.simple.2 lowestMap
      (fun h ↦ hLowestMap (by ext v; exact LinearMap.congr_fun h v))
  have hStable (X : exchangeLie) z (hz : z ∈ F₀.range) :
      quaternionicCompactMatrixAction s lowestNegativeType.action
        (exchangePlaneLeviLieHom e (X, 0)) z ∈ F₀.range := by
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hz
    refine LinearMap.mem_range.mpr ⟨ρ X v, ?_⟩
    let D := exchangeAmbientCompactTangent s m e X
    let Y := exchangePlaneLeviLieHom e (X, 0)
    have hD : (quaternionicCompactProductDefiningLieEquiv (s + m) s D).2 =
        exchangeSignLieEquiv (Fin s) Y := by
      change ((quaternionicCompactProductDefiningLieEquiv (s + m) s)
        ((quaternionicCompactProductDefiningLieEquiv (s + m) s).symm
          (quaternionicCompactLinePositiveHom s m Y, exchangeSignLieEquiv (Fin s) Y))).2 = _
      rw [LieEquiv.apply_symm_apply]
    have hjD : j (ρ X v) =
        TauCeti.Comodule.coactComponent (tangentFunctional globalCoordinates D) (j v) :=
      hLowestInj ((hj X v).trans
        (exchangeAmbientCompactMap_intertwines s m e (chamberFamily t.val a) lowestMap X (j v)))
    have hNeg := hLowestNegativeDifferential D (j v)
    rw [← hjD, hD] at hNeg
    change Q (lowestNegativeCoordinates (j (ρ X v))) =
      quaternionicCompactMatrixAction s lowestNegativeType.action Y
        (Q (lowestNegativeCoordinates (j v)))
    exact (congrArg Q hNeg).trans
      (hQuarterTurnCompactCovariance lowestNegativeType.action Y (lowestNegativeCoordinates (j v))).symm
  have hQP : lowestNegativeQuarterTurn * P = P * lowestNegativeQuarterTurn := by
    apply Subtype.ext
    change (Complex.I • symplecticSignMatrix (Fin s) ℂ) * P.val =
      P.val * (Complex.I • symplecticSignMatrix (Fin s) ℂ)
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg (fun A ↦ Complex.I • A) (hNativePermutationSignMatrix (Equiv.swap (e 0) (e 1))).symm
  have hTransport (v : Fin δ.dim → ℂ) :
      Q (lowestNegativeCoordinates ((pointRepresentation δ.action) κ v)) =
        lowestNegativeSymplectic P (Q (lowestNegativeCoordinates v)) := by
    have hκ : κ = (complexMatrixPoint s m)
        (symplecticReindex (S := ℂ) finSumFinEquiv (symplecticDirectSum (P, 1)), P) := by
      change (chamberCompactReordering m) a * ((chamberCompactReordering m) (a₂))⁻¹ = _
      rw [he]
      exact hExchangeRelativeReordering a e
    rw [hκ, hLowestNegativeSymplecticCoordinates]
    change (lowestNegativeSymplectic lowestNegativeQuarterTurn * lowestNegativeSymplectic P)
        (lowestNegativeCoordinates v) =
      (lowestNegativeSymplectic P * lowestNegativeSymplectic lowestNegativeQuarterTurn)
        (lowestNegativeCoordinates v)
    rw [← map_mul, ← map_mul, hQP]
  have hQInj : Function.Injective Q := by
    intro u v huv
    have h := congrArg (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹) huv
    change (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹ * Q) u =
      (lowestNegativeSymplectic lowestNegativeQuarterTurn⁻¹ * Q) v at h
    dsimp only [Q] at h
    rw [← map_mul, inv_mul_cancel, map_one] at h
    exact h
  intro v
  have hmem := hLowestExchangePlaneStable lowestNegativeType e F₀.range hStable g₂⁻¹ (F₀ v) (F₀.mem_range_self v)
  have hp : exchangePlanePoint e ℂ g₂ = P := hExchangePlanePointSwap e
  rw [map_inv, hp] at hmem
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hmem
  refine ⟨w, lowestNegativeCoordinates.injective (hQInj ?_)⟩
  change Q (lowestNegativeCoordinates ((pointRepresentation δ.action) κ (j w))) =
    Q (lowestNegativeCoordinates (j v))
  rw [hTransport]
  change lowestNegativeSymplectic P (F₀ w) = F₀ v
  rw [hw]
  let ρ := lowestNegativeSymplectic
  exact LinearMap.congr_fun ((ρ.map_mul P P⁻¹).symm.trans
    ((congrArg lowestNegativeSymplectic (mul_inv_cancel P)).trans ρ.map_one)) (F₀ v)

end ClassicalFPP.SectionFive.Chamber
