import ClassicalFPP.SelectedBottomLayerIsotypic
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.CompactQuotientLeviType
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section

open CategoryTheory LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀

local instance {S U W : Type*} [CommRing S] [HopfAlgebra ℂ S]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]
    [TauCeti.Comodule ℂ S U] [TauCeti.Comodule ℂ S W] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ S U W) := Module.addCommMonoidToAddCommGroup ℂ

/-- A compact Levi type whose shifted weight is an ambient highest weight
has dimension at most the dimension of the ambient type. The quotient
defining compact nilradical coinvariants provides the comparison. -/
theorem BottomLayerCartan.leviType_dim_le_of_shifted_highestWeight
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) : τ.dim ≤ δ.dim := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e₀ : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e₀.symm
  obtain ⟨v, hv, hcart, hpos⟩ :=
    P.compactTypePairLift_highest C.ambientPoints D δ _ hδ
  obtain ⟨e, _⟩ := C.compactPair_nilradical_equiv_determinantTwist T
    (P.compactTypePairLift_irreducible C.ambientPoints δ) _ v hv hcart hpos τ ξ hτ rfl
  let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
  let R := actionCoinvariantRelations
    (OT.action.toLinearMap.comp Q.compactOppositeNilradical.incl.toLinearMap)
  let p : T.V →ₗ[ℂ] (Fin τ.dim → ℂ) := e.toLinearMap.comp R.mkQ
  have hp : Function.Surjective p := e.surjective.comp R.mkQ_surjective
  have h := LinearMap.finrank_le_finrank_of_surjective hp
  rw [e₀.finrank_eq] at h
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using h

end ClassicalFPP
