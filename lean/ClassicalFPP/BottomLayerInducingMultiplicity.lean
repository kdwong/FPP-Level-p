import ClassicalFPP.CompactBottomLayerLeviMultiplicity
import ClassicalFPP.CompactQuotientLeviType
import ClassicalFPP.DeterminantIsotypicUntwist
import ClassicalFPP.ComoduleHomCongr

noncomputable section

open CategoryTheory TauCeti TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.Representations ClassicalFPP.SectionFour
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ ι κ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints

set_option maxHeartbeats 2300000 in
/-- The Bernstein multiplicity space of the compact bottom layer is the
multiplicity space of the corresponding type in the original Levi module. -/
theorem exists_compactBottomLayer_inducingMultiplicityEquiv
    (D₀ : ι → TauCeti.Subcoalgebra ℂ (ℂ ⊗[ℝ] A₀))
    (hD : DirectSum.IsInternal (fun i ↦ (D₀ i).toSubmodule))
    (hDfin : ∀ i, FiniteDimensional ℂ (D₀ i).toSubmodule)
    (S : κ → TauCeti.Subcoalgebra ℂ B)
    (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
    (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
    (i₀ : ι) (h₀ : (D₀ i₀).toSubmodule = ℂ ∙ (1 : ℂ ⊗[ℝ] A₀))
    (j₀ : κ) (hj₀ : (S j₀).toSubmodule = ℂ ∙ (1 : B))
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (Z : Representations.{u} Q.leviPair)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = (ξ + C.noncompactShift) A • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement, T.action (Y : P.k) v = 0) :
    letI := PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
    let BK := PairHecke.bernsteinDerived D₀ hD hDfin S hS hSfin
      (Q.compactLiePairRestriction hC) (P.compactLiePair_preservesBracket hC)
      (Q.compactLieAtLeviGroup_preservesBracket hC) Q.degree
    letI := τ.action
    letI := Z.coaction
    Nonempty ((T ⟶
      BK.obj (Q.oppositeInducedCompactSubmodule hC Z).asGK) ≃ₗ[ℂ]
      Hom ℂ B (Fin τ.dim → ℂ) Z.V) := by
  let _ := PairHecke.enoughProjectives S hS hSfin (Q.compactLieAtLeviGroup_preservesBracket hC)
  let OT := Q.compactOppositeTypeCoefficient hC hB T
  let W := Q.CompactOppositeNilradicalCoinvariants hC hB OT
  let U := Q.CompactOppositeDeterminantLeviSpace hC hB Z
  let _ : AddCommGroup W := Submodule.Quotient.addCommGroup _
  let _ : AddCommGroup U := TensorProduct.addCommGroup
  let cW := Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
  let cU := Q.compactOppositeDeterminantLeviCoaction hC hB Z
  let χ := Q.noncompactDeterminantCharacter hC hB
  let σ := characterTwistLeviType χ τ
  let _ := cW
  let _ := cU
  let _ := Z.coaction
  let _ := σ.action
  let _ := twist (V := Z.V) χ
  let E₀ := Q.compactBottomLayer_compactHomIsoLeviHom hC hB T Z S hS j₀ hj₀
    D₀ hD hDfin hSfin i₀ h₀ (CompactHecke.localUnit S hS (Singleton.singleton j₀))
    (CompactHecke.integralAtTrivial_left S hS j₀ hj₀)
    (CompactHecke.integralAtTrivial_one S hS j₀ hj₀)
  obtain ⟨e, he⟩ := C.compactPair_nilradical_equiv_determinantTwist T hT
    (ξ + C.noncompactShift) v hv hcart hpos τ ξ hτ rfl
  let E₁ : Hom ℂ B W U ≃ₗ[ℂ] Hom ℂ B (Fin σ.dim → ℂ) Z.V :=
    RationalComodule.linearEquivComoduleHomCongr e
      (Q.compactBottomLayerCoefficientUntwist hC hB Z φ) he
      (Q.compactBottomLayerCoefficientUntwist_colinear hC hB Z φ)
  exact ⟨E₀.toLinearEquiv.trans (E₁.trans (characterTwistHomEquiv χ τ.action Z.coaction).symm)⟩

end ClassicalFPP.BottomLayerCartan
