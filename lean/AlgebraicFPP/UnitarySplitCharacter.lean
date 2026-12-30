import AlgebraicFPP.UnitarySplitWeight
import AlgebraicFPP.UnitaryTranslatedEvaluation
import AlgebraicFPP.SummandCharacterEvaluation

/-! Infinitesimal character of each split matrix summand. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

open PolarRestriction
variable (k : Fin d.length)
local notation "m" => (d.block k).topSize + (d.block k).bottomSize
local notation "I" => Fin (p + q)
local notation "M" => UnitaryMatrixLie p q
local notation "N" => Matrix (Fin (m)) (Fin (m)) ℂ

variable (σ : d.SplitSlot ≃ (Fin p ⊕ Fin q))
  (hs : ∀ i, Sum.elim d.topBlock d.bottomBlock (σ i) = i.1)

/-- Infinitesimal character on the actual split summand of the
translated principal series, with no simplicity assumption on that series. -/
theorem split_character (u : ℝ) (Z : Representations.{0} Q.leviPair)
    (hZ : Q.IsPrincipalSeries Z) :
    HasInfinitesimalCharacter ((Q.translated u Z).comp (Q.splitInclusion k σ hs))
      (matrixShiftedCartanCharacter (m) (lowerCartanProjection (m)) (principalRow d k u)) := by
  obtain ⟨f,hf,hsep⟩ := Q.translated_evaluation u Z hZ
  let r (i : Fin (m)) := principalRow d k u i.rev - matrixStandardRho (m) i
  have h (X : N) (hx : ∀ i j, i < j → X i j = 0) (v : Z.V) :
      f (Q.translated u Z (Q.splitInclusion k σ hs X) v) = (∑ i, r i * X i i) * f v := by
    let b : Q.borel := ⟨_,Q.splitInclusion_borel k σ hs X hx⟩
    rw [hf _ b rfl,Q.splitInclusion_weight k σ hs u X b rfl]
  rw [matrixShiftedCartanCharacter_permutation (m) _ (lowerCartanProjection_spec (m))
    _ Fin.revPerm]
  refine summand_character_of_evaluation (Q.translated u Z) (m)
    (Q.splitInclusion k σ hs) (Q.splitInclusion_commutes k σ hs) f hsep _ ?_ ?_
  · intro H v
    exact h H.val (fun i j hij ↦ H.property (ne_of_lt hij)) v
  intro X v
  rw [h X.val (fun i j hij ↦ X.property i j hij.le)]
  simp only [X.property _ _ le_rfl,mul_zero,Finset.sum_const_zero,zero_mul]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
