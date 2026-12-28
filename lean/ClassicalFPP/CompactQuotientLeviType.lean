import ClassicalFPP.CompactHighestGrading
import ClassicalFPP.LeviHighestWeightComparison
import ClassicalFPP.NoncompactDeterminantHighestWeight
import ClassicalFPP.CompactTypeGradingSimplicity

noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (characterTwistLeviType)
open scoped TensorProduct

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

section Representations

universe u
variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- The prescribed compact quotient identification for arbitrary finite
irreducible compact joint modules and arbitrary base universes. -/
theorem compactPair_nilradical_equiv_determinantTwist
    (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ H : D.h, T.action (H : P.k) v = μ H • v)
    (hpos : ∀ Y : positiveRootSubalgebra D.h D.positiveElement,
      T.action (Y : P.k) v = 0)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
    let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
    let σ := characterTwistLeviType
      (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ
    letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
    letI := σ.action
    ∃ e : W ≃ₗ[ℂ] (Fin σ.dim → ℂ),
      (e.toLinearMap.rTensor B).comp (TauCeti.Comodule.coact (R := ℂ) (C := B)) =
        (TauCeti.Comodule.coact (R := ℂ) (C := B)).comp e.toLinearMap := by
  let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
  let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
  letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
  let σ := characterTwistLeviType
    (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ
  letI := σ.action
  have hg := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  have hs : Nontrivial W ∧ ∀ S : TauCeti.Subcomodule ℂ B W, S = ⊥ ∨ S = ⊤ :=
    Q.compactType_nilradicalCoinvariants_simple_of_grading C.ambientPoints C.leviPoints
      T C.ambientConnected hT (μ C.compactGrading) hg.1 hg.2.2 hg.2.1
  have hG : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hHv : T.action Q.compactGradingElement v = μ C.compactGrading • v :=
    (congrArg (fun X : P.k ↦ T.action X v) hG).trans (hcart C.compactGrading)
  have hW : C.HasLeviHighestWeight (inferInstance : TauCeti.Comodule ℂ B W) μ :=
    Q.compactType_nilradicalProjection_highest C.ambientPoints C.leviPoints T C μ v
      (Q.compactType_nilradicalProjection_ne_zero_of_maximal C.ambientPoints C.leviPoints
        T (μ C.compactGrading) hg.1 hg.2.2 v hv hHv) hcart hpos
  have hσ : C.IsLeviHighestWeight σ μ :=
    (congrArg (fun a ↦ C.IsLeviHighestWeight σ a) hshift).mpr
      ((Q.noncompactDeterminantTwist_highestWeight_iff C τ ξ).mpr hτ)
  exact C.exists_rationalEquiv_of_same_leviHighestWeight hs σ.simple μ hW hσ

end Representations

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

/-- For every original bottom-layer Cartan and parabolic, the actual
compact nilradical quotient is the prescribed determinant-twisted Levi
type. All grading, nonvanishing, simplicity and rational comparison
assertions are proved from the original hypotheses. -/
theorem compactType_nilradical_equiv_determinantTwist
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    let T := P.compactTypeGKModule C.ambientPoints δ
    let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
    let W := Q.CompactOppositeNilradicalCoinvariants C.ambientPoints C.leviPoints OT
    let σ := characterTwistLeviType
      (Q.noncompactDeterminantCharacter C.ambientPoints C.leviPoints) τ
    letI := Q.compactOppositeNilradicalCoinvariantCoaction C.ambientPoints C.leviPoints OT
    letI := σ.action
    ∃ e : W ≃ₗ[ℂ] (Fin σ.dim → ℂ),
      (e.toLinearMap.rTensor B).comp (TauCeti.Comodule.coact (R := ℂ) (C := B)) =
        (TauCeti.Comodule.coact (R := ℂ) (C := B)).comp e.toLinearMap := by
  let T := P.compactTypeGKModule C.ambientPoints δ
  letI : FiniteDimensional ℂ T.V := by
    change FiniteDimensional ℂ (Fin δ.dim → ℂ)
    infer_instance
  obtain ⟨v, hv, hcart, hpos⟩ :=
    (P.compactTypeGKModule_highest_iff C.ambientPoints D δ μ).mp hδ
  exact C.compactPair_nilradical_equiv_determinantTwist T
    (P.compactTypeGKModule_irreducible C.ambientPoints δ) μ v hv hcart hpos τ ξ hτ hshift

end ClassicalFPP.BottomLayerCartan
