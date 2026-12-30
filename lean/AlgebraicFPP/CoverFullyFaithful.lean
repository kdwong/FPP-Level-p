import AlgebraicFPP.AlgebraicCover
import ClassicalFPP.InjectiveCorestriction
import SharedGK.Subquotients.SubquotientCriterion
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Pullback along a covering is exact and fully faithful. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra CategoryTheory
open WithConv HopfAlgebra
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule SectionFour TauCeti.Comodule

attribute [local instance 100] LieRing.ofAssociativeRing
open Representations
variable {A B g h : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
namespace AlgebraicCover
variable {P : GKCoordinates A g} [R : P.Presentation] {Q : GKCoordinates B h} [S : Q.Presentation]
  (F : AlgebraicCover P Q)

theorem reflects_intertwines (X Z : Representations.{0} P) (f : X.V →ₗ[ℂ] Z.V)
    (hf : (F.pull X).Intertwines (F.pull Z) f) : X.Intertwines Z f := by
  refine ⟨?_,?_⟩
  · intro x v
    obtain ⟨y,rfl⟩ := F.lie.surjective x
    exact hf.1 y v
  have he := hf.2
  unfold Representations.coact at he
  rw [F.pull_coaction X,F.pull_coaction Z] at he
  exact ((corestrict_colinear_iff F.coordinates.toCoalgHom F.injective
    X.coaction Z.coaction f).mp he.symm).symm

/-- An intertwiner between pulled modules intertwines the original
compact actions since the map on coordinates is injective. -/
def fullyFaithful : F.pullFunctor.FullyFaithful where
  preimage {X Y} f := ofMap (linearMap (X := F.pull X) (Y := F.pull Y) f)
    (F.reflects_intertwines X Y _ (morphism_intertwines f))
  map_preimage _ := Representations.hom_ext rfl
  preimage_map _ := Representations.hom_ext rfl

instance pull_additive : F.pullFunctor.Additive where
  map_add := by intros; exact Representations.hom_ext rfl

instance pull_mono : F.pullFunctor.PreservesMonomorphisms where
  preserves {X Y} f _ := GK.mono_of_injective (F.pullFunctor.map f) (GK.injective f)

instance pull_epi : F.pullFunctor.PreservesEpimorphisms where
  preserves {X Y} f _ := GK.epi_of_surjective (F.pullFunctor.map f) (GK.surjective f)

end AlgebraicCover

end ClassicalFPP
