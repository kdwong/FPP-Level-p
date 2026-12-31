import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualFrame

/-! The compact root data and the central half-turn in mixed signature. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ClassicalFPP.SectionSeven
open SectionSix
open OrdinaryGrading OrthogonalAxes OrthogonalReflection
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {r b : ℕ} {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin 0) (Fin r) (Fin 1) (Fin b)))
  [ρ : P.pairCoordinates.Presentation]
  (hθ : P.theta = signatureRealCartan (Fin 0) (Fin r) (Fin 1) (Fin b))
  (D : CompactWeightData P)
  (hD : D.h = signatureStandardCompactCartan (Fin 0) (Fin r) (Fin 1) (Fin b) P)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)
  (hpos : D.positiveElement = signatureChosenPositiveElement (Fin 0) (Fin 1) P D hθ hD)
  (hc : ∀ t : ℂ ⊗[ℝ] A, t*t=t → t=0 ∨ t=1)

local notation "e₀" => Basis.ofEquivFun (signatureChosenCompactCartanEquiv (Fin 0)
  (Fin r) (Fin 1) (Fin b) P D hθ hD)

include C hpos hc in
theorem mixed_cartan (T : SpinTorus D (e₀)) (j : Fin r) :
    Inner P ∧ PlaneCoordinates D (e₀) ∧
      ∀ Y, RationalComodule.atPoint T.z P.adjoint Y = Y :=
  ⟨inner_of_spin_torus (Fin 0) (Fin r) (Fin 1) (Fin b) P D hθ hD T ρ.separates hc
      (Or.inl inferInstance),
    mixed_compact_coordinates P hθ D C hD hpos,
    signature_half_turn P hθ D Q C hD (by decide) (by decide) T ⟨.inl j⟩⟩

end

theorem mixed_card {r b : ℕ} (fit : r ≤ b) :
    Fintype.card (OrthogonalCompactIndex (Fin 0) (Fin r) (Fin 1) (Fin b)) + 1 =
      4*r + 2*(b-r+1) := by
  simp only [OrthogonalCompactIndex,CompactRowIndex,Fintype.card_sum,Fintype.card_fin]
  omega

#print axioms mixed_cartan
#print axioms mixed_card
end ClassicalFPP.SectionSeven
