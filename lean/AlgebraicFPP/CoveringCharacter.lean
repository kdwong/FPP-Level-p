import AlgebraicFPP.CoveredAdmissible
import AlgebraicFPP.SimpleCompactNormalization
import ClassicalFPP.SectionFourCharacterTwistTypes
import ClassicalFPP.CompactTypeInflation

/-! Compact types on a covering group after a common character translation. -/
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
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (τ : CompactType B) (d : RationalRepresentation B V) (z : GroupLike ℂ (ℂ ⊗[ℝ] B))

/-- The compact type obtained by tensoring by a line. -/
abbrev translated : CompactType B where
  dim := τ.dim
  action := letI := τ.action; RationalComodule.twist z
  simple := characterTwist_simple z τ.action τ.simple

theorem translated_occurs :
    (τ.translated z).Occurs (letI := d; RationalComodule.twist (V := V) z) ↔ τ.Occurs d :=
  characterTwistLeviType_occurs_iff z ⟨τ.dim,τ.action,τ.simple⟩ d

theorem translated_isotypic :
    (τ.translated z).isotypic (letI := d; RationalComodule.twist (V := V) z) = τ.isotypic d :=
  characterTwistLeviType_isotypic z ⟨τ.dim,τ.action,τ.simple⟩ d

theorem translated_once (hm : τ.OccursOnce d) :
    (τ.translated z).OccursOnce (letI := d; RationalComodule.twist (V := V) z) :=
  (characterTwistHomEquiv z τ.action d).finrank_eq.symm.trans hm

end CompactType

namespace SectionSeven.PairCover
variable (X : Representations.{0} P) (τ : CompactType A)

abbrev shifted : Representations.{0} Q := pairCharacterTwist χ (L.pull X)

abbrev shiftedType : CompactType B :=
  (corestrictCompactType L.coordinates.toCoalgHom L.injective τ).translated χ.value

theorem shifted_simple (hi : X.IsIrreducible) : (L.shifted χ X).IsIrreducible :=
  pairCharacterTwist_irreducible χ (L.pull X) (L.pull_simple X hi)

theorem shifted_hc (hi : X.IsIrreducible) (hc : X.IsHarishChandra) :
    (L.shifted χ X).IsHarishChandra := by
  apply ((L.shifted χ X).isHC_iff_of_simple (L.shifted_simple χ X hi)).mpr
  have h := L.pull_admissible X hc
  unfold shifted
  rw [pairCharacterTwist_coaction]
  intro n d hd
  exact characterTwist_finiteMultiplicities χ.value (L.pull X).coaction
    (fun τ ↦ h τ.dim τ.action τ.simple) ⟨n,d,hd⟩

theorem shifted_occurs :
    (L.shiftedType χ τ).Occurs (L.shifted χ X).coaction ↔ τ.Occurs X.coaction := by
  unfold shifted shiftedType
  rw [pairCharacterTwist_coaction,CompactType.translated_occurs,L.pull_coaction X]
  exact compactType_occurs_corestrict_iff _ L.injective τ X.coaction

theorem shifted_isotypic :
    (L.shiftedType χ τ).isotypic (L.shifted χ X).coaction = τ.isotypic X.coaction := by
  unfold shifted shiftedType
  rw [pairCharacterTwist_coaction,CompactType.translated_isotypic,L.pull_coaction X]
  exact compactType_isotypic_corestrict_eq _ L.injective τ X.coaction

theorem shifted_once (hm : τ.OccursOnce X.coaction) :
    (L.shiftedType χ τ).OccursOnce (L.shifted χ X).coaction := by
  unfold shifted shiftedType
  rw [pairCharacterTwist_coaction,L.pull_coaction X]
  apply CompactType.translated_once
  exact (corestrictHomEquiv_of_injective L.coordinates.toCoalgHom L.injective
    τ.action X.coaction).finrank_eq.symm.trans hm

end SectionSeven.PairCover

end ClassicalFPP
