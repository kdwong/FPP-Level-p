import ClassicalFPP.RightInductionRealWeights
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedCompactTypeHom

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "R" => Q.C.rootSystem
local notation "B₀" => D.weightForm
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

/-- Real shifted highest weights in the selected constituent follow
from their occurrences in the actual middle-degree induction. -/
theorem selected_shiftedHighestWeight_isReal_hc
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible)
    {X : Langlands.HarishChandra.HC.{u} ρX.pair} (S : ABPTV.BottomLayerSubquotient Q Z X)
    (τ : LeviCompactType B) (ξ μ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (δ : CompactType A₀) (η : C.Weight) (hδ : D.IsHighestWeight δ η)
    (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) :
    C.IsRealWeight (η + 2 • D.rho) := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D δ η hδ
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom_hc Z S δ hocc
  exact C.rightInduction_shiftedHighestWeight_isReal Z hZ τ ξ μ «λ» hτ hτocc hμ «hλ»
    Q.degree T (P.compactTypePairLift_irreducible C.ambientPoints δ) η v hv hcart hpos f hf

end ClassicalFPP.BottomLayerCartan
