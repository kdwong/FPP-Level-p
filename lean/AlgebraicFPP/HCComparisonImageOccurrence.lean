import ClassicalFPP.ComparisonImageOccurrence
import AlgebraicFPP.HCForms

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 650000

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Z : Representations.{u} Q.leviPair)

local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "RK" => zuckermanDerived (P.compactLiePair_preservesBracket hC)
  (Q.compactLieAtLeviGroup_preservesBracket hC) Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "I" => Q.oppositeInducedPair (Q.normalizedLevi Z)
local notation "W" => Q.rightCohomologicalInduction Q.degree Z
local notation "a" => Q.normalizedOppositeToCoinduced Z
local notation "f" => (R).map (a)
local notation "Y" => intertwinerImage (f)
local notation "S" => Q.oppositeInducedCompactSubmodule hC Z
local notation "β" => Q.rightCohomologicalInductionBottomLayerMap hC Z hB
local notation "J₀" => intertwinerImage (a)

end ClassicalFPP.ProperThetaStableParabolic


namespace ClassicalFPP.BottomLayerCartan

open ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P}
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "R" => zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
  Q.restriction.toCoalgHom.toLinearMap Q.degree
local notation:max "J" Z:arg => intertwinerImage ((R).map (Q.normalizedOppositeToCoinduced Z))

/-- If the comparison image is irreducible, the prescribed multiplicity
identifies that image with the selected constituent. -/
theorem exists_selectedComparisonImageIso_of_irreducible_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) (hJ : (J Z).IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hselect : ∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
      Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
      δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y)) :
    Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ J Z) := by
  let f := (R).map (Q.normalizedOppositeToCoinduced Z)
  let i : J Z ⟶ Q.rightCohomologicalInduction Q.degree Z :=
    ofMap (linearImage f).inclusion (linearImage f).inclusion_intertwines
  apply hselect (J Z) hJ ⟨J Z, i, 𝟙 (J Z), Subtype.val_injective, fun x ↦ ⟨x, rfl⟩⟩
  letI := δ.action; letI := (J Z).coaction; letI := τ.action; letI := Z.coaction
  have hComparisonEquiv := C.exists_comparisonImageMultiplicityEquiv_leviMultiplicity
    Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc
  obtain ⟨e⟩ := hComparisonEquiv
  obtain ⟨g, hg⟩ := hτocc
  refine ⟨e.symm g, fun h ↦ hg ?_⟩
  have he : e.symm g = 0 := Hom.ext (fun u ↦ LinearMap.congr_fun h u)
  have hg₀ : g = 0 := e.symm.injective (he.trans e.symm.map_zero.symm)
  exact congrArg Hom.toLinearMap hg₀

/-- The comparison-image identification transports entire compact
multiplicity spaces to the selected ambient irreducible. -/
theorem selected_shifted_multiplicity_eq_of_comparisonImageIso_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (e : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ J Z)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction) :
    letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction; letI := τ.action; letI := Z.coaction
    Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z.V) =
      Module.finrank ℂ (Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) := by
  letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction; letI := (J Z).coaction
  letI := τ.action; letI := Z.coaction
  let p := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines e.hom))
  have hp : Function.Bijective p :=
    ⟨postcompose_injective _ (injective_of_mono e.hom),
      postcompose_surjective C.ambient_isLinearlyReductive _ (surjective_of_epi e.hom)⟩
  have hComparisonDim := C.exists_comparisonImageMultiplicityEquiv_leviMultiplicity
    Eₐ Eₗ Z lam hχ δ τ ξ hδ hτ hτocc
  obtain ⟨eZ⟩ := hComparisonDim
  exact ((LinearEquiv.ofBijective p hp).trans eZ).finrank_eq.symm

end ClassicalFPP.BottomLayerCartan
