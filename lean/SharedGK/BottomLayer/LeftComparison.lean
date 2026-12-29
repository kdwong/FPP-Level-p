import SharedGK.BottomLayer.LeftSelection
import ClassicalFPP.ComparisonBottomLayerMap
import SharedGK.Comparison.MiddleComparison

/-! The normalized comparison from left to right cohomological induction. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "ha" => C.ambient_isLinearlyReductive
local notation "hb" => C.levi_isLinearlyReductive
local notation "H" => ambient P ha
local notation "J" => levi Q hb
local notation "R" => ambientPresentation P ha
local notation "L" => leviPresentation Q hb
local notation "𝓛" => leftInduction Q ha hb Q.degree
local notation "𝓡" => rightInduction Q ha hb Q.degree

open Opposite
local notation "Eₐ" => ambientBlocks ha P
local notation "Eₗ" => leviBlocks Q hb

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "F" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)
local notation "𝓘" => Q.leftCohomologicalInduction (Eₐ).summand (Eₐ).internal (Eₐ).finite
  (Eₗ).summand (Eₗ).internal (Eₗ).finite Q.degree
local notation "e" => leftInductionIdentity Q ha hb Q.degree

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient comparison identifies the prescribed multiplicities. Its
restriction to the left compact layer is the right compact map, up to the
middle-degree comparison on the source. -/
theorem comparesBottomLayers_of_ambient
    (cmp : HasAmbientComparison Q ha hb hC hB)
    (Z : GK.{0} J) (lam : Module.Dual ℂ Q.C.h)
    (τ : LeviCompactType B) (ξ : C.Weight) (δ : CompactType A₀)
    (hχ : HasLeviParameter C Z lam) (hτ : IsLowestLevi C Z τ ξ)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift)) : ComparesBottomLayers C Z δ := by
  letI := ambientPresentation P ha
  letI := restrictedPresentation Q hb
  letI := (Eₐ).decidable
  letI := (Eₗ).decidable
  let T := P.compactTypePairLift hC δ
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI := PairHecke.enoughProjectives (Eₗ).summand (Eₗ).internal (Eₗ).finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives (Eₗ).summand (Eₗ).internal (Eₗ).finite
    (Q.compactOppositeParabolicPair_preservesBracket hC hB)
  letI := PairHecke.enoughProjectives (Eₗ).summand (Eₗ).internal (Eₗ).finite
    (Q.compactLieAtLeviGroup_preservesBracket hC)
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest hC D δ _ hδ
  obtain ⟨φ⟩ := Q.compactOppositeDeterminantScalarEquiv_nonempty hC hB
  let ε := Q.compactLeviOppositeDualDeterminant hC hB φ
  obtain ⟨E₀, hE₀⟩ := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    (Eₐ).summand (Eₐ).internal (Eₐ).finite (Eₗ).summand (Eₗ).internal (Eₗ).finite hC hB
    (Eₐ).trivial (Eₐ).trivial_eq (Eₗ).trivial (Eₗ).trivial_eq ε
  obtain ⟨E, hE⟩ := cmp ε
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let f := E.hom.app I ≫ (zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
    Q.restriction.toCoalgHom.toLinearMap Q.degree).map (Q.normalizedOppositeToCoinduced Z)
  have hmap := Q.compactComparison_leftBottomLayer_map
    (Eₐ).summand (Eₐ).internal (Eₐ).finite (Eₗ).summand (Eₗ).internal (Eₗ).finite hC hB
    (Eₐ).trivial (Eₐ).trivial_eq (Eₗ).trivial (Eₗ).trivial_eq Z φ E₀ hE₀ E hE
  have hocc := (LeviCompactType.occurs_iff_containsType (P := Q.leviPair) τ Z).mpr hτ.1
  let M := (linearCoyoneda ℂ _).obj (op T)
  haveI : IsIso (M.map ((F).map f)) := (Q.comparison_compactHom_maps_isIso
    (Eₐ).summand (Eₐ).internal (Eₐ).finite (Eₗ).summand (Eₗ).internal (Eₗ).finite hC hB
    (Eₐ).trivial (Eₐ).trivial_eq (Eₗ).trivial (Eₗ).trivial_eq Z C lam hχ τ ξ hτ.2.1 hocc
    T (P.compactTypePairLift_irreducible hC δ) v hv hcart hpos ε E₀ f hmap).2
  refine ⟨f, ⟨(ModuleCat.mono_iff_injective (M.map ((F).map f))).mp inferInstance,
    (ModuleCat.epi_iff_surjective (M.map ((F).map f))).mp inferInstance⟩, ?_⟩
  have hrange := compact_range_of_square (E₀.app (Q.oppositeInducedCompactSubmodule hC Z).asGK)
    (leftCompactInclusion C Z) (Q.rightCohomologicalInductionBottomLayerMap hC Z hB)
    ((F).map f) hmap
  exact hrange

end ClassicalFPP.ABPTV
