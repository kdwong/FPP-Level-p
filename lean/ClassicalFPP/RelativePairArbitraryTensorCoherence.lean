import ClassicalFPP.RelativePairTensorCoherence
import ClassicalFPP.RelativePairCoinvariantCycles

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule ClassicalFPP.Representations
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.LieCochain
universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (h₁ : l (1 : B) = 1)
  (X T : Representations.{u} P) [FiniteDimensional ℂ T.V]

local instance arbitraryTensorProjectives : (tensorRight T hB).PreservesProjectiveObjects :=
  tensorRight_preservesProjectiveObjects hB T

local notation "K" => relativePairComplex H P Q hP hi hB hinc hder
local notation "J₁" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ X l hl h₁
local notation "J₂" => relativePairProjectiveResolutionArbitrary H P Q hP hi hB hinc hder hQ
  (tensorProduct X T hB) l hl h₁
local notation "F" => tensorRight T hB

/-- Reassociation of the standard relative resolutions with an arbitrary first coefficient. -/
def relativePairArbitraryTensorResolutionAssocIso :
    ((F).mapHomologicalComplex (ComplexShape.down ℕ)).obj (J₁).complex ≅ (J₂).complex :=
  (Functor.mapHomologicalComplexCompIso (tensorRightAssocIso hB X T) (ComplexShape.down ℕ)).app (K)

local notation "aK" => relativePairArbitraryTensorResolutionAssocIso H P Q hP hi hB hinc hder hQ l hl h₁ X T

set_option backward.isDefEq.respectTransparency false in
/-- The reassociation respects the augmentations, without a finiteness assumption on the first coefficient. -/
theorem relativePairArbitraryTensorResolutionAssocIso_augmentation :
    (aK).hom.f 0 ≫ (J₂).π.f 0 = (F).map ((J₁).π.f 0) := by
  let red : IsLinearlyReductive.{u} B :=
    CompactHecke.isLinearlyReductive_of_normalizedIntegral hB l hl h₁
  let J₀ := relativePairProjectiveResolution H P Q hP hi hB hinc hder hQ red
  apply hom_ext
  apply TensorProduct.ext_threefold
  intro a x t
  change linearMap ((J₂).π.f 0)
      (linearMap (tensorAssocIso hB ((K).X 0) X T).hom ((a ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t)) =
    (linearMap ((J₁).π.f 0)).rTensor T.V ((a ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t)
  rw [tensorAssocIso_hom_tmul, LinearMap.rTensor_tmul]
  change (linearMap (J₀.π.f 0) a).down • (x ⊗ₜ[ℂ] t) =
    ((linearMap (J₀.π.f 0) a).down • x) ⊗ₜ[ℂ] t
  simp only [TensorProduct.smul_tmul']

set_option backward.isDefEq.respectTransparency false in
/-- Reassociation is an augmented morphism of the actual projective resolutions. -/
def relativePairArbitraryTensorResolutionAssocHom :
    ProjectiveResolution.Hom ((F).mapProjectiveResolution (J₁)) (J₂)
      (𝟙 (tensorProduct X T hB)) where
  hom := (aK).hom
  hom_f_zero_comp_π_f_zero := by
    have hπ := LeftDerived.mapProjectiveResolution_augmentation_zero (F) (J₁)
    have hid := ChainComplex.single₀_map_f_zero (𝟙 (tensorProduct X T hB))
    exact (relativePairArbitraryTensorResolutionAssocIso_augmentation
      H P Q hP hi hB hinc hder hQ l hl h₁ X T).trans
      (hπ.symm.trans ((Category.comp_id _).symm.trans
        (congrArg (fun f ↦ ((F).mapProjectiveResolution (J₁)).π.f 0 ≫ f) hid.symm)))

variable [EnoughProjectives (Representations.{u} P)]

/-- The explicit standard comparison for a coefficient tensored with a finite compact module. -/
def relativePairTensorCoinvariantAssocComparison :
    (((coinvariantFunctor P).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      ((F).mapProjectiveResolution (J₁)).complex) ⟶
        compactPairRelativeChainComplex H P Q hP hi hB (tensorProduct X T hB) :=
  ((coinvariantFunctor P).mapHomologicalComplex (ComplexShape.down ℕ)).map (aK).hom ≫
    (relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ (tensorProduct X T hB)).inv

set_option backward.isDefEq.respectTransparency false in
/-- The explicit comparison sends an exterior generator to its relative chain class,
with the arbitrary inducing coefficient and finite compact coefficient in their original order. -/
theorem relativePairTensorCoinvariantAssocComparison_tmul
    (n : ℕ) (w : ⋀[ℂ]^n g) (x : X.V) (t : T.V) :
    (relativePairTensorCoinvariantAssocComparison H P Q hP hi hB hinc hder hQ l hl h₁ X T).f n
      ((coinvariantRelations (tensorProduct (tensorProduct ((K).X n) X hB) T hB)).mkQ
        ((compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder n).action
          (exteriorPower.map n H.toSubmodule.mkQ w) ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t)) =
      compactPairRelativeChainProjection H P Q hP hi hB (tensorProduct X T hB) n
        (w ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] t)) := by
  let u : ((K).X n).V := compactLieInducedGenerator H (relativeExteriorGKModule H P Q hP hi hB hinc hder n).action
    (exteriorPower.map n H.toSubmodule.mkQ w)
  let e₀ := relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ (tensorProduct X T hB)
  change e₀.inv.f n
    (((coinvariantFunctor P).map (tensorAssocIso hB ((K).X n) X T).hom).hom
      ((coinvariantRelations (tensorProduct (tensorProduct ((K).X n) X hB) T hB)).mkQ
        ((u ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t))) = _
  rw [coinvariantFunctor_map_mkQ]
  change e₀.inv.f n
    ((coinvariantRelations (tensorProduct ((K).X n) (tensorProduct X T hB) hB)).mkQ
      (linearMap (tensorAssocIso hB ((K).X n) X T).hom ((u ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] t))) = _
  rw [tensorAssocIso_hom_tmul]
  exact relativePairTensorCoinvariantChainIso_inv_tmul H P Q hP hi hB hinc hder hQ
    (tensorProduct X T hB) n w (x ⊗ₜ[ℂ] t)

set_option backward.isDefEq.respectTransparency false in
/-- The actual relative homology comparison for the tensored standard resolution
is induced by explicit reassociation, for every algebraic inducing module. -/
theorem relativePairCoinvariantHomologyIso_tensor_assoc (n : ℕ) :
    (relativePairCoinvariantHomologyIso H P Q hP hi hB hinc hder hQ l hl h₁
      (tensorProduct X T hB) ((F).mapProjectiveResolution (J₁)) n).hom =
      HomologicalComplex.homologyMap
        (((coinvariantFunctor P).mapHomologicalComplex (ComplexShape.down ℕ)).map (aK).hom ≫
          (relativePairTensorCoinvariantChainIso H P Q hP hi hB hinc hder hQ (tensorProduct X T hB)).inv) n := by
  apply relativePairCoinvariantHomologyIso_hom_eq_of_lift
  exact (relativePairArbitraryTensorResolutionAssocIso_augmentation
    H P Q hP hi hB hinc hder hQ l hl h₁ X T).trans
      (LeftDerived.mapProjectiveResolution_augmentation_zero (F) (J₁)).symm

end ClassicalFPP.LieCochain
