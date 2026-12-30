import AlgebraicFPP.CoverDescendingType
import AlgebraicFPP.ConnectedLieMap
import ClassicalFPP.RationalFirstLevelTransport

/-! A descending compact type determines a Harish--Chandra module
of the quotient pair, together with the isomorphism on the covering. -/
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
open Representations RationalComodule SectionFour CompactFactor TauCeti.Comodule
namespace SectionSeven.PairCover

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (L : PairCover Γ γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B
attribute [local instance 100] LieRing.ofAssociativeRing
variable [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))]
  (hc : ∀ z : ℂ ⊗[ℝ] B, z*z = z → z = 0 ∨ z = 1)
  (Y : Representations.{0} Q) (hi : Y.IsIrreducible) (hh : Y.IsHarishChandra)

include hc hi hh in
theorem descends_with_type (τ : CompactType A)
    (ho : (L.shiftedType χ τ).Occurs Y.coaction) :
    ∃ X : Representations.{0} P, X.IsIrreducible ∧ X.IsHarishChandra ∧
      τ.Occurs X.coaction ∧ Nonempty (L.shifted χ X ≅ Y) := by
  obtain ⟨X,hX,hcX,e,he⟩ := L.of_translated_type χ hc Y hi hh τ ho
  have hn : e.toLinearMap ≠ 0 := by
    letI := hX.1
    obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
    intro hz
    exact hv (e.injective ((LinearMap.congr_fun hz v).trans
      (LinearMap.congr_fun hz 0).symm))
  obtain ⟨u⟩ := iso_of_nonzero_lie_map hc (L.shifted χ X) Y
    (L.shifted_simple χ X hX) hi e.toLinearMap hn (by
      intro x v
      unfold shifted
      rw [pairCharacterTwist_action,map_add,map_smul]
      exact he x v)
  refine ⟨X,hX,hcX,(L.shifted_occurs χ X τ).mp ?_,⟨u⟩⟩
  letI := (L.shifted χ X).coaction
  letI := Y.coaction
  let f : TauCeti.Comodule.Hom ℂ (B₀) (L.shifted χ X).V Y.V :=
    ⟨linearMap u.hom,(morphism_intertwines u.hom).2.symm⟩
  exact (compactType_occurs_iff_of_bijectiveRationalHom (L.shifted χ X).coaction Y.coaction f
    ⟨injective_of_mono u.hom,surjective_of_epi u.hom⟩ _).mpr ho

end SectionSeven.PairCover
end ClassicalFPP
