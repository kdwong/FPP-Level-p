import AlgebraicFPP.Symplectic.FibreMatrices
import AlgebraicFPP.Symplectic.SignedSymplecticDiagonal
import ClassicalFPP.SectionFourSymplecticCartan

/-! The centralizer of a strictly positive diagonal in a symplectic Lie algebra. -/

noncomputable section
open Matrix LieAlgebra
open scoped Matrix Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 660000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP.PolarRestriction.Fibre
open SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [dI : DecidableEq I] (w : I → ℝ)
local notation "P" => LieAlgebra.Symplectic.sp I ℂ
local notation "A" => Matrix I I ℂ
local notation "D" => Matrix.diagonal (fun i ↦ (w i : ℂ))

theorem centralizer_entry {X : P} (hx : ⁅symplecticLevi (D),X⁆ = 0)
    (i j : I ⊕ I)
    (hij : nativeSignedDiagonal (fun k ↦ (w k : ℂ)) i ≠
      nativeSignedDiagonal (fun k ↦ (w k : ℂ)) j) : X.val i j = 0 := by
  have h := congrArg (fun Z : P ↦ Z.val i j) hx
  change ⁅(symplecticLevi (D)).val, X.val⁆ i j = 0 at h
  rw [symplecticLevi_diagonal_matrix,symplectic_diagonal_bracket] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hij)

theorem centralizer_support {X : P} (hx : ⁅symplecticLevi (D),X⁆ = 0) :
    Supported w X.val.toBlocks₁₁ := by
  intro i j hij
  apply centralizer_entry w hx (.inl i) (.inl j)
  change (w i : ℂ) ≠ (w j : ℂ)
  exact_mod_cast hij

private theorem compact_of_blocks (X : P)
    (hX : X.val.toBlocks₁₂ = 0 ∧ X.val.toBlocks₂₁ = 0) :
    X = symplecticLevi X.val.toBlocks₁₁ := by
  let ord := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have he : dI = ord.toDecidableEq := Subsingleton.elim _ _
  subst dI
  letI : LinearOrder I := ord
  exact symplectic_compact_eq_Levi X hX

theorem centralizer_block (hw : ∀ i, 0 < w i) {X : P} (hx : ⁅symplecticLevi (D),X⁆ = 0) :
    X = symplecticLevi X.val.toBlocks₁₁ := by
  have hn (i j : I) : (w i : ℂ) ≠ -(w j : ℂ) := by
    rw [← Complex.ofReal_neg]
    exact_mod_cast (show w i ≠ -w j from ne_of_gt (lt_trans (neg_neg_of_pos (hw j)) (hw i)))
  refine compact_of_blocks X ⟨?_, ?_⟩
  · ext i j
    exact centralizer_entry w hx (.inl i) (.inr j) (hn i j)
  · ext i j
    exact centralizer_entry w hx (.inr i) (.inl j) (hn j i).symm

theorem supported_centralizes {U : A} (h : Supported w U) :
    ⁅symplecticLevi (D),symplecticLevi U⁆ = 0 := by
  have he : ⁅(D),U⁆ = 0 := by
    ext i j
    rw [symplectic_diagonal_bracket,Matrix.zero_apply]
    by_cases hij : w i = w j
    · rw [hij,sub_self,zero_mul]
    rw [h i j hij,mul_zero]
  rw [← symplecticLevi.map_lie,he,map_zero]

end ClassicalFPP.PolarRestriction.Fibre
