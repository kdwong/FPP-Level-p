import AlgebraicFPP.CoveringCharacter
import ClassicalFPP.SectionThreeUnitaryLocal

/-! The block parametrization on a cover with a common translation. -/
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
  {p q : ℕ} (F : UnitarySignatureContext P p q) {γ : PairConjugation Q}
  (L : PairCover F.conjugation γ)
  (χ : PairCharacter Q)
local notation "A₀" => ℂ ⊗[ℝ] A
local notation "B₀" => ℂ ⊗[ℝ] B

namespace UnitarySignatureContext

/-- The block parametrization on a connected covering group, with a
fixed unitary scalar translation in the labeling of compact types. -/
def onCover : UnitarySignatureContext Q p q where
  conjugation := γ
  compactType w hw := L.shiftedType χ (F.compactType w hw)
  representation d := L.shifted χ (F.representation d)
  harishChandra d hd := L.shifted_hc χ _ (F.irreducible d hd) (F.harishChandra d hd)
  irreducible d hd := L.shifted_simple χ _ (F.irreducible d hd)
  tangent u := corestrictRationalComodule L.coordinates.toCoalgHom (F.tangent u)

local notation "T" => UnitarySignatureContext.onCover F L χ

theorem cover_occurs (d : UnitaryBlockDatum p q) (w : UnitaryWeight p q)
    (hw : w.IsDominantIntegral) :
    ((T).compactType w hw).Occurs ((T).representation d).coaction ↔
      (F.compactType w hw).Occurs (F.representation d).coaction :=
  L.shifted_occurs χ _ _

theorem cover_weightSpace (d : UnitaryBlockDatum p q) (w : UnitaryWeight p q)
    (hw : w.IsDominantIntegral) :
    (T).weightSpace d w hw = F.weightSpace d w hw :=
  L.shifted_isotypic χ _ _

theorem cover_lowest (d : UnitaryBlockDatum p q) (w : UnitaryWeight p q) :
    (T).IsLowest d w ↔ F.IsLowest d w := by
  unfold IsLowest
  simp only [cover_occurs]

theorem cover_normalized (d : UnitaryBlockDatum p q)
    (H : ((T).representation d).InvariantHermitianForm (T).conjugation)
    (b : (F.representation d).InvariantHermitianForm F.conjugation)
    (he : H.toForm = b.toForm) :
    (T).Normalized d H ↔ F.Normalized d b := by
  unfold Normalized PositiveOn
  simp only [cover_lowest,cover_occurs,cover_weightSpace,he]
  exact Iff.rfl

end UnitarySignatureContext

end ClassicalFPP
