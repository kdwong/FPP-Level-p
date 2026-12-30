import AlgebraicFPP.CompactHighestTranslation
import AlgebraicFPP.CoveringCompactRestriction
import AlgebraicFPP.UnitaryShiftTrace

/-! A trace character on a unitary covering factor from a lifted compact highest weight. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open CompactFactor SectionFour SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g B l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
  {p q : ℕ} {T : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates T)
  {γ : PairConjugation Q} (π : PairCover T.conjugation γ)
  {A₀ B₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B₀] [HopfAlgebra ℂ B₀]
  {P₀ : CartanPair A₀ g₀} {Q₀ : ProperThetaStableParabolic P₀ B₀}
  {D : CompactWeightData P₀} (V : BottomLayerCartan D Q₀)
local notation "𝔨" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B)
namespace UnitaryMatrixCoordinates

/-- On a unitary summand, a comparison with a shifted differential
of the standard compact type integrates the required trace character. -/
theorem character_of_translated_type
    (hc : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
    (hb : C.HasStandardCompactTypes)
    (R : AlgebraicGroupLieAlgebra ℂ B₀ →ₗ⁅ℂ⁆ 𝔨) (hR : Function.Surjective R)
    (f : 𝔨 → UnitaryMatrixLie p q) (hf : ∀ Z, C.lie (π.lie (Q.inclusion Z)) = f Z)
    (u : ℝ) (w : UnitaryWeight p q) (hw : w.IsDominantIntegral) (ξ : V.Weight)
    (hlift : ∀ δ : CompactType B, UnitaryCompactHighest (p := p) (q := q) f 0 δ w →
      ∀ ℓ : 𝔨 →ₗ⁅ℂ⁆ ℂ, (∀ Z, ℓ Z = -(u : ℂ) * (f Z).trace) →
        V.TangentHighest ((shiftedAction (compactAction δ) ℓ).comp R) ξ)
    (τ : CompactType B) (hτ : V.TangentHighest ((compactAction τ).comp R) ξ)
    (Y : Representations.{0} Q) (ho : τ.Occurs Y.coaction) :
    ∃ χ : PairCharacter Q, χ.differential = C.shiftTrace π u ∧ χ.IsUnitary γ ∧
      (π.shiftedType χ (T.compactType w hw)).Occurs Y.coaction := by
  let δ := corestrictCompactType π.coordinates.toCoalgHom π.injective (T.compactType w hw)
  have hδ : UnitaryCompactHighest (p := p) (q := q) f 0 δ w := by
    rw [← (show (fun Z ↦ C.lie (π.lie (Q.inclusion Z))) = f from funext hf)]
    exact π.restrictedType_highest C.lie _ w (C.compact_highest hb w hw)
  refine translated_of_highest hc V γ (C.shiftTrace π u) (C.shiftTrace_skew π u)
    δ τ R hR ξ (hlift δ hδ _ ?_) hτ Y.coaction ho
  intro Z
  change C.shiftTrace π u (Q.inclusion Z) = _
  rw [C.shiftTrace_apply,hf]

end UnitaryMatrixCoordinates

end ClassicalFPP
