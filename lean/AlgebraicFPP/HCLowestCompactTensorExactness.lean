import ClassicalFPP.LowestCompactTensorExactness
import AlgebraicFPP.HCForms

noncomputable section

open CategoryTheory ClassicalFPP.LieCochain ClassicalFPP.RationalComodule
open TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.Comodule.tensor

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)
  {S W : Type u} [AddCommGroup S] [Module ℂ S] [TauCeti.Comodule ℂ B S]
  [AddCommGroup W] [Module ℂ W] [TauCeti.Comodule ℂ B W]

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "R" => Q.noncompactRadicalDegree
local notation "Pk" => P.compactLiePair hC
local notation "Res" => Representations.restrictCompactFunctor (Q.compactLiePairRestriction hC)
local notation "N" => P.k.comap Q.u.incl
local notation "E" => fun r ↦ ⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)
local notation "Dᵣ" => fun r ↦ Module.Dual ℂ (E r)
local notation "cD" => Q.transverseExteriorDualCoaction hB hC
local notation "cN" => Q.compactRadicalComodule hC hB
local notation "cC" => Representations.tensorCoefficientCochainCoaction hB cN (S := S)
local notation "M" => Representations.tensorCoefficientCochainMap hB cN (S := S)
local notation "ExactAt" => Q.CompactNilradicalTensorMultiplicityExact hC hB (S := S)

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (Q.u ⧸ (N).toSubmodule)).exteriorPower r)

abbrev compactNilradicalTensorMultiplicityExact_of_costBound_hc :=
  C.compactNilradicalTensorMultiplicityExact_of_pairCostBound (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) (S := S) (W := W)

local notation "Xₖ" => (Representations.restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)).obj X.obj

theorem compactNilradicalTensorMultiplicityExact_of_lowest_hc
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (δ : CompactType A₀) (μ ξ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    (τ : LeviCompactType B) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (n r : ℕ) (hr : r < R)
    (j : let _ := cD r; Hom ℂ B W (Dᵣ r)) (p : Hom ℂ B W S)
    (hj : Function.Injective j) (hp : Function.Surjective p) :
    let _ := τ.action
    ExactAt ((Res).obj Xₖ) (Fin τ.dim → ℂ) n :=
  C.compactNilradicalTensorMultiplicityExact_of_costBound_hc X hredA hredB μ ξ lambdaA
    (fun _ _ ↦ C.compactType_cost_le_of_isLowest hlow hδ)
    τ hτ hshift hlambda hq n r hr j p hj hp

end ClassicalFPP.BottomLayerCartan
