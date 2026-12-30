import AlgebraicFPP.CoveringCharacter
import ClassicalFPP.CompactTypeDescent

/-! Descent of compact types through a translated covering representation. -/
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
open RationalComodule SectionFour SectionSeven

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {Γ : PairConjugation P} {γ : PairConjugation Q} (L : PairCover Γ γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace CompactType

theorem translated_cancel (τ : CompactType B) (z : GroupLike ℂ (B₀)) :
    (τ.translated z⁻¹).translated z = τ :=
  congrArg (fun t : LeviCompactType (B₀) ↦ (⟨t.dim,t.action,t.simple⟩ : CompactType B))
    (characterTwistLeviType_cancel z ⟨τ.dim,τ.action,τ.simple⟩)

end CompactType

namespace SectionSeven.PairCover

/-- A compact type in a translated pullback descends after the
inverse translation. The action is recovered on the same vector space. -/
theorem descend_shifted (X : Representations.{0} P) (τ : CompactType B)
    (ho : τ.Occurs (L.shifted χ X).coaction) :
    ∃ σ : CompactType A, σ.Occurs X.coaction ∧ L.shiftedType χ σ = τ := by
  have h : (τ.translated χ.value⁻¹).Occurs (L.pull X).coaction := by
    apply ((τ.translated χ.value⁻¹).translated_occurs (L.pull X).coaction χ.value).mp
    rw [τ.translated_cancel]
    unfold shifted at ho
    rw [pairCharacterTwist_coaction] at ho
    exact ho
  rw [L.pull_coaction X] at h
  obtain ⟨σ,hσ,he⟩ := compactType_descends_of_occurs_corestrict
    L.coordinates.toCoalgHom L.injective X.coaction _ h
  refine ⟨σ,hσ,?_⟩
  unfold shiftedType
  rw [he,τ.translated_cancel]

end SectionSeven.PairCover

end ClassicalFPP
