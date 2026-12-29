import SharedGK.MultiplicitySpaces.MultiplicityLifts
import ClassicalFPP.CompactQuotientLeviType
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.CompactBottomLayerTensorNondegenerate

/-! The determinant identification on individual compact intertwining maps. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (characterTwistLeviType)
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4000

universe u
open HopfAlgebra in
/-- The tensor of an intertwiner with a type vector has precisely the
pairing prescribed by simultaneous untwisting. -/
private theorem untwist_tensor_pairing {B₀ V₀ L₀ W₀ U₀ : Type*}
    [CommRing B₀] [HopfAlgebra ℂ B₀] [AddCommGroup V₀] [Module ℂ V₀]
    [AddCommGroup L₀] [Module ℂ L₀] [AddCommGroup W₀] [Module ℂ W₀]
    [AddCommGroup U₀] [Module ℂ U₀]
    (χ : GroupLike ℂ B₀) (a : TauCeti.Comodule ℂ B₀ V₀)
    (d : TauCeti.Comodule ℂ B₀ L₀) (w : TauCeti.Comodule ℂ B₀ W₀)
    (x : TauCeti.Comodule ℂ B₀ U₀) (e : W₀ ≃ₗ[ℂ] V₀) (l : U₀ ≃ₗ[ℂ] L₀)
    (he : letI := a
          e.toLinearMap.rTensor B₀ ∘ₗ w.coact = (twist (V := V₀) χ).coact ∘ₗ e.toLinearMap)
    (hl : letI := d
          l.toLinearMap.rTensor B₀ ∘ₗ x.coact = (twist (V := L₀) χ).coact ∘ₗ l.toLinearMap)
    (b : L₀ →ₗ⋆[ℂ] L₀ →ₗ[ℂ] ℂ) (p : U₀ →ₗ⋆[ℂ] U₀ →ₗ[ℂ] ℂ)
    (hp : ∀ x y, b (l x) (l y) = p x y) :
    letI := w
    letI := x
    let E := RationalComodule.evaluation (A := B₀) (U := W₀) (V := U₀)
    ∃ (u : V₀ ≃ₗ[ℂ] W₀) (m : linearIntertwiners a d ≃ₗ[ℂ] linearIntertwiners w x),
      ∀ f g v t, p (E (m f ⊗ₜ[ℂ] u v)) (E (m g ⊗ₜ[ℂ] u t)) =
        b (ABPTV.typeEvaluation a d f v) (ABPTV.typeEvaluation a d g t) := by
  letI := w
  letI := x
  obtain ⟨m, hm⟩ := ABPTV.simultaneous_twist_evaluation χ a d w x e l he hl
  have hv (f) (v) : l (RationalComodule.evaluation (A := B₀) (U := W₀) (V := U₀)
      (m f ⊗ₜ[ℂ] e.symm v)) = ABPTV.typeEvaluation a d f v := by
    rw [evaluation_tmul]
    exact (hm f (e.symm v)).trans (congrArg (ABPTV.typeEvaluation a d f) (e.apply_symm_apply v))
  refine ⟨e.symm, m, fun f g v t ↦ ?_⟩
  exact (hp _ _).symm.trans (congrArg₂ (fun s t ↦ b s t) (hv f v) (hv g t))

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "γK" => P.compactLiePairConjugation hA C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint

variable (L : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hA hB T
local notation "W" => Q.CompactOppositeNilradicalCoinvariants hA hB (OT)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hA hB L
local notation "cW" => Q.compactOppositeNilradicalCoinvariantCoaction hA hB (OT)
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hA hB L

private local instance leviQuotientAddGroup : AddCommGroup (W) :=
  Submodule.Quotient.addCommGroup _

private local instance leviCoefficientAddGroup : AddCommGroup (U) :=
  TensorProduct.addCommGroup

local notation "M" => (letI := cW; letI := cU; TauCeti.Comodule.Hom ℂ B (W) (U))

private local instance leviMultiplicityAddGroup : AddCommGroup (M) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "ev" => (letI := cW; letI := cU;
  RationalComodule.evaluation («A» := B) («U» := (W)) (V := (U)))


set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a multiplicity vector on a vector in the matched compact type
recovers the original inducing form, after the two determinant twists cancel. -/
theorem exists_leviMultiplicity_evaluation
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (bL : L.InvariantHermitianForm γL)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hT : T.IsIrreducible) (x : T.V) (hx : x ≠ 0)
    (hxH : ∀ s : D.h, T.action (s : P.k) x = (ξ + C.noncompactShift) s • x)
    (hxN : ∀ y : positiveRootSubalgebra D.h D.positiveElement, T.action (y : P.k) x = 0)
    : ∃ (e : (Fin τ.dim → ℂ) ≃ₗ[ℂ] (W))
        (m : linearIntertwiners τ.action L.coaction ≃ₗ[ℂ] (M)),
      ∀ f g v w,
        Q.compactBottomLayerCoefficientSourceForm hA hB C.realAdjoint L φ bL
            ((ev) (m f ⊗ₜ[ℂ] e v)) ((ev) (m g ⊗ₜ[ℂ] e w)) =
          bL.toForm (ABPTV.typeEvaluation τ.action L.coaction f v)
            (ABPTV.typeEvaluation τ.action L.coaction g w) := by
  letI := cW
  letI := cU
  let χ := Q.noncompactDeterminantCharacter hA hB
  let σ := characterTwistLeviType χ τ
  have hquot := C.compactPair_nilradical_equiv_determinantTwist T hT
    (ξ + C.noncompactShift) x hx hxH hxN τ ξ hτ rfl
  let e : (W) ≃ₗ[ℂ] (Fin τ.dim → ℂ) := Classical.choose hquot
  have he : e.toLinearMap.rTensor B ∘ₗ (cW).coact = σ.action.coact ∘ₗ e.toLinearMap :=
    Classical.choose_spec hquot
  let l := Q.compactBottomLayerCoefficientUntwist hA hB L φ
  let p := Q.compactBottomLayerCoefficientSourceForm hA hB C.realAdjoint L φ bL
  have hp (v w : (U)) : bL.toForm (l v) (l w) = p v w :=
    Q.compactBottomLayerCoefficientUntwist_form hA hB L φ C.realAdjoint bL v w
  have hl := Q.compactBottomLayerCoefficientUntwist_colinear hA hB L φ
  have h := untwist_tensor_pairing (B₀ := B) (V₀ := Fin τ.dim → ℂ) (L₀ := L.V)
    (W₀ := (W)) (U₀ := (U)) χ τ.action L.coaction (cW) (cU) e l he hl bL.toForm p hp
  exact h

end ClassicalFPP.BottomLayerCartan
