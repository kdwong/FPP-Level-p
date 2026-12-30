import AlgebraicFPP.CoveringCompactHighest
import AlgebraicFPP.UnitaryCoverSigns
import AlgebraicFPP.UnitaryFactorSelection
import ClassicalFPP.UnitaryBlockCharacters

/-! Unitary lowest-type selection on a covering via the ordinary unitary group. -/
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
attribute [local instance 100] LieRing.ofAssociativeRing
open RationalComodule SectionFour SectionSeven

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℝ A]
  [CommRing B] [HopfAlgebra ℝ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing l] [LieAlgebra ℂ l]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
  {Q : GKCoordinates (ℂ ⊗[ℝ] B) l} [Q.Presentation]
  {p q : ℕ} (F : UnitarySignatureContext P p q) {γ : PairConjugation Q}
  (L : PairCover F.conjugation γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace UnitarySignatureContext

/-- The standard unitary parametrization lifts to any connected
cover. Only the prescribed lowest-type constituent and its usual
multiplicity one are required from the parametrization. -/
theorem selection_on_cover
    (C : UnitaryMatrixCoordinates F) (std : C.IsStandard)
    (inputs : F.ChainSigns) (pts : SectionFive.CompactRealization γ)
    (hχ : χ.IsUnitary γ) (f : l ≃ₗ⁅ℂ⁆ UnitaryMatrixLie p q)
    (hf : ∀ y, C.lie (L.lie y) = f y)
    (u : ℝ) (ht : ∀ y, χ.differential y = -(u : ℂ) * (f y).trace)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid)
    (hm : (F.compactType d.lowestWeight hd.2.2.2.2.2.2).OccursOnce
      (F.representation d).coaction)
    (Y : Representations.{0} Q)
    (hy : Nonempty (L.shifted χ (F.representation d) ≅ Y)) :
    UnitaryFactorSelection γ f u d hd Y := by
  refine ⟨F.onCover L χ,rfl,?_,F.chain_signs_on_cover L χ pts hχ inputs,
    (F.cover_lowest L χ d d.lowestWeight).mpr (std.2.2 d hd).1,
    L.shifted_once χ _ _ hm,hy⟩
  intro w hw
  have ha := L.shiftedType_highest χ C.lie u
    (fun y ↦ by rw [hf,ht]) (F.compactType w hw) w (C.compact_highest std.1 w hw)
  simp only [hf] at ha
  exact ha

end UnitarySignatureContext

end ClassicalFPP
