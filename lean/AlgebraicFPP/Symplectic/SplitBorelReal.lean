import AlgebraicFPP.Symplectic.SplitGramInvolution
import ClassicalFPP.SectionSixNormalizedBorelCharacter

/-! The real form in a maximally split basis of a block Levi. -/

noncomputable section
open Matrix WithConv ClassicalFPP.SectionFour ClassicalFPP.SectionSix
open scoped TensorProduct Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
    {F : UnitarySignatureContext P p q}

    {C : UnitaryMatrixCoordinates F} {d : UnitaryBlockDatum p q}
    {B D : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
    (Q : C.BlockInductionCoordinates d B D)

namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
local notation "M" => UnitaryMatrixLie p q
local notation "J" => unitarySignatureMatrix p q

open private ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul
  from ClassicalFPP.SectionFourUnitaryCartanDeterminant

/-- Entries of the Lie action in the chosen split basis. -/
def splitLie (x : g) : M := (Q.splitBasis⁻¹ : M) * C.lie x * (Q.splitBasis : M)

theorem splitLie_conjugate (x : g) :
    Q.splitLie (F.conjugation.lie x) =
      -(d.splitGram Q.order * (Q.splitLie x).conjTranspose * d.splitGram Q.order) := by
  have hg : d.splitGram Q.order = (Q.splitBasis⁻¹ : M) * J * (Q.splitBasis : M) := by
    rw [Matrix.inv_eq_left_inv Q.orthonormal]
    exact Q.hermitian.symm
  have hstar : (Q.splitLie x).conjTranspose =
      (Q.splitBasis⁻¹ : M) * (C.lie x).conjTranspose * (Q.splitBasis : M) := by
    rw [splitLie,Matrix.inv_eq_left_inv Q.orthonormal,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [hstar,hg,ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,
    ClassicalFPP.SectionFour.unitaryMatrixConjugate_mul,splitLie,C.lieConjugation,mul_neg,neg_mul]

theorem splitLie_diagonal (x : g) (i : Fin (p+q)) :
    Q.splitLie (F.conjugation.lie x) i i =
      -conj (Q.splitLie x (unitarySplitReflection Q.order i) (unitarySplitReflection Q.order i)) := by
  rw [splitLie_conjugate,Matrix.neg_apply,d.splitGram_diagonal,Matrix.conjTranspose_apply]
  rfl

/-- Real conjugation preserves the upper triangular condition inside
every split Levi block. -/
theorem splitLie_upper (x : g) (hx : x ∈ Q.borel) (i j : Fin (p+q))
    (h : (Q.order j).2.val < (Q.order i).2.val) :
    Q.splitLie (F.conjugation.lie x) i j = 0 := by
  rw [splitLie_conjugate,Matrix.neg_apply,d.splitGram_sandwich,Matrix.conjTranspose_apply]
  have hz : Q.splitLie x (d.mirror Q.order j) (d.mirror Q.order i) = 0 := by
    by_cases he : (Q.order i).1 = (Q.order j).1
    · exact ((Q.borel_entries x).mp hx).2 _ _ (d.mirror_lt Q.order i j he h)
    apply unitarySplitLeviMatrix_offBlock Q x ((Q.borel_entries x).mp hx).1
    rw [d.order_mirror,d.order_mirror]
    exact Ne.symm he
  rw [hz,star_zero,mul_zero,zero_mul,neg_zero]

end UnitaryMatrixCoordinates.BlockInductionCoordinates
end ClassicalFPP
