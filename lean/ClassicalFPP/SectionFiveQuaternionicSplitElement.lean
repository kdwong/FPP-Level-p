import ClassicalFPP.SectionFiveQuaternionicCartan
import ClassicalFPP.SectionFourSymplecticRadical
import ClassicalFPP.SectionSixSignatureLevels

/-! The actual real split element for the ordinary quaternionic parabolic. -/

noncomputable section
open Matrix LieAlgebra ClassicalFPP.SectionSix
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "ε" => signaturePlaneSign I J
local notation "hε" => signaturePlaneSign_square I J
local notation "L" => quaternionicSymplecticRealLie ε
local notation "A" B => Matrix.fromBlocks (0 : Matrix I I ℂ) B (Matrix.conjTranspose B) (0 : Matrix J J ℂ)
local notation "D" => Matrix.fromBlocks (1 : Matrix I I ℂ) 0 0 (-1 : Matrix J J ℂ)

private theorem crossLevi_star (B : Matrix I J ℂ) :
    star (SectionFour.symplecticLevi (A B)).val = (SectionFour.symplecticLevi (A B)).val := by
  simp [SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_transpose, Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]

private theorem signatureDouble_blocks :
    (doubledRealForm (Matrix.diagonal ε)).map (algebraMap ℝ ℂ) =
      Matrix.fromBlocks D 0 0 D := by
  rw [quaternionicSignatureForm_complex]
  ext ((i | j) | (i | j)) ((k | l) | (k | l)) <;>
    simp [signaturePlaneSign, Matrix.fromBlocks, Matrix.diagonal_apply, Matrix.one_apply] <;>
    split_ifs <;> simp

private theorem crossLevi_real (B : Matrix I J ℂ) :
    SectionFour.symplecticLevi (A B) ∈ L := by
  rw [quaternionicSymplecticRealLie_mem, crossLevi_star, signatureDouble_blocks]
  simp [SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose, Matrix.fromBlocks_add,
    Matrix.fromBlocks_neg]

/-- An off-diagonal Hermitian block determines an element of the
noncompact part of the original quaternionic real Lie algebra. -/
def quaternionicCrossSplitElement (B : Matrix I J ℂ) : L :=
  ⟨SectionFour.symplecticLevi (A B), crossLevi_real B⟩

theorem quaternionicCrossSplitElement_matrix (B : Matrix I J ℂ) :
    (quaternionicCrossSplitElement B).val.val =
      SectionFour.symplecticLeviMatrix (A B) := rfl

/-- The Cartan involution negates this actual real element. -/
theorem quaternionicCrossSplitElement_theta (B : Matrix I J ℂ) :
    quaternionicSymplecticCartan ε hε (quaternionicCrossSplitElement B) =
      -quaternionicCrossSplitElement B := by
  apply Subtype.ext
  apply Subtype.ext
  change -star (SectionFour.symplecticLevi (A B)).val =
    -(SectionFour.symplecticLevi (A B)).val
  rw [crossLevi_star]

/-- The rectangular diagonal pairing the first `s` positive quaternionic
coordinates with the `s` negative coordinates. -/
def quaternionicResidualSplitBlock (s m : ℕ) (d : Fin s → ℝ) :
    Matrix (Fin (s + m)) (Fin s) ℂ :=
  fun i j ↦ if i = j.castAdd m then (d j : ℂ) else 0

/-- The real split element in the original algebra of `Sp(s+m,s)`.
The residual compact factor has dimension `m`. -/
def quaternionicResidualSplitElement (s m : ℕ) (d : Fin s → ℝ) :
    quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s)) :=
  quaternionicCrossSplitElement (quaternionicResidualSplitBlock s m d)

/-- The split element belongs to the minus-one eigenspace of the
original Cartan involution, including in every zero-rank case. -/
theorem quaternionicResidualSplitElement_theta (s m : ℕ) (d : Fin s → ℝ) :
    quaternionicSymplecticCartan _ (signaturePlaneSign_square (Fin (s + m)) (Fin s))
      (quaternionicResidualSplitElement s m d) = -quaternionicResidualSplitElement s m d :=
  quaternionicCrossSplitElement_theta _

/-- Each prescribed split parameter is an entry of the actual real element. -/
theorem quaternionicResidualSplitElement_entry (s m : ℕ) (d : Fin s → ℝ) (j : Fin s) :
    (quaternionicResidualSplitElement s m d).val.val
      (.inl (.inl (j.castAdd m))) (.inl (.inr j)) = (d j : ℂ) := by
  simp [quaternionicResidualSplitElement, quaternionicCrossSplitElement,
    SectionFour.symplecticLevi, SectionFour.symplecticLeviMatrix,
    quaternionicResidualSplitBlock, Matrix.fromBlocks]

/-- A nonzero prescribed parameter gives a nonzero split element. -/
theorem quaternionicResidualSplitElement_ne_zero (s m : ℕ) (d : Fin s → ℝ)
    (j : Fin s) (hj : d j ≠ 0) : quaternionicResidualSplitElement s m d ≠ 0 := by
  intro hz
  have he := congrArg (fun X : quaternionicSymplecticRealLie
      (signaturePlaneSign (Fin (s + m)) (Fin s)) ↦
    X.val.val (.inl (.inl (j.castAdd m))) (.inl (.inr j))) hz
  rw [quaternionicResidualSplitElement_entry] at he
  exact hj (Complex.ofReal_injective he)

end ClassicalFPP.SectionFive
