import AlgebraicFPP.Symplectic.FibreDiagonal
import AlgebraicFPP.Symplectic.QuaternionicLowerParameter
import AlgebraicFPP.Symplectic.QuaternionicGradingRoots

/-! The difference of the two quaternionic gradings is supported on the selected axes. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionSix ClassicalFPP.SectionFour
open scoped Matrix Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.Contents
open PolarRestriction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q r t : ℕ}
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
local notation "I" => Fin p ⊕ Fin q
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "G" => ℂ ⊗[ℝ] g₀
local notation "P" => originalQuaternionicSymplecticCartanPair p q
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "H" => quaternionicFullCartan ε hε
local notation "T" => originalQuaternionicCompactCartan p q
local notation "a₀" => originalQuaternionicCompactCartanBasis p q
local notation "b" => originalQuaternionicFullWeightBasis p q
private local instance (r t : ℕ) : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (r t : ℕ) : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t))) :=
  isKilling_complexification
    («L» := quaternionicSymplecticRealLie (signaturePlaneSign (Fin r) (Fin t)))
open SymplecticSum

variable (α : Weight p) (β : Weight q) (hα : Antitone α) (hβ : Antitone β)
  (i₀ : Fin p ⊕ Fin q)
local notation "c" => quaternionicContentCoordinates α β
local notation "Q" => quaternionicContentProperParabolic α β hα hβ i₀
local notation "j" => LieSubalgebra.inclusion (Q).cartan_le_levi
local notation "a" => coordinateBasis p q

local notation "D" => realization α β hα hβ i₀
variable (γ : Weight r) (η : Weight t) (hγ : Antitone γ) (hη : Antitone η)
  (k₀ : Fin r ⊕ Fin t)
local notation "J" => Fin r ⊕ Fin t
local notation "c₁" => quaternionicContentCoordinates γ η
local notation "Q₁" => quaternionicContentProperParabolic γ η hγ hη k₀
local notation "b₁" => originalQuaternionicFullWeightBasis r t
local notation "a₁" => coordinateBasis r t
local notation "D₁" => realization γ η hγ hη k₀

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

theorem diagonal_in_levi (w : I → ℝ) :
    (D).matrix ((j) (quaternionicFullCartanParameter ε hε w)) =
      Matrix.diagonal fun i ↦ (w i : ℂ) := by
  rw [matrix_levi]
  change ((E) (quaternionicDiagonalGrading ε hε w)).val.toBlocks₁₁ = _
  rw [quaternionicDiagonalGrading_matrix]
  rfl

local notation "j₁" => LieSubalgebra.inclusion (Q₁).cartan_le_levi

/-- Inside the original Lie algebra, the grading of the retained
symplectic factor is the difference of the content grading and the
grading obtained by setting the selected entries equal to zero. -/
theorem difference {flip : Bool} {e : Fin r ⊕ Fin t → Fin p ⊕ Fin q}
    (he : RowAxes flip e) {S : Set ℝ} (hsel : ∀ i, (c) i ∈ S ↔ i ∈ Set.range e)
    (hc : (c₁) = (c) ∘ e)
    {B : Type} [CommRing B] [HopfAlgebra ℂ B]
    (V : ProperThetaStableParabolic (originalQuaternionicSymplecticCartanPair p q) B)
    [V.ambientPair.Presentation] (C : BottomLayerCartan (originalQuaternionicCompactWeightData p q) V)
    (ht : originalQuaternionicCartanEquiv p q C.compactGrading =
      quaternionicFullCartanParameter ε hε (LowerAxes.cut α β S)) :
    (((lowerSelection α β γ η he hsel hc).inclusion (D) (D₁))
      ((j₁) (Q₁).grading)).val = (Q).grading.val - V.grading.val := by
  let d := lowerSelection α β γ η he hsel hc
  let v := LowerAxes.cut α β S
  let y := quaternionicFullCartanParameter ε hε v
  have hy : V.grading.val = y.val := by
    have h := (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
    exact h.trans ((originalQuaternionicCartanEquiv_include p q C.compactGrading).symm.trans
      (congrArg Subtype.val ht))
  rw [hy]
  suffices h : d.inclusion (D) (D₁) ((j₁) (Q₁).grading) =
      (j) (Q).grading - (j) y from congrArg Subtype.val h
  apply (D).inj
  change (D).matrix (d.extension (D) (D₁) ((j₁) (Q₁).grading)) = _
  rw [Fibre.Selection.extension_matrix,map_sub]
  have hm := diagonal_in_levi α β hα hβ i₀ (c)
  have hn := diagonal_in_levi γ η hγ hη k₀ (c₁)
  have hk := diagonal_in_levi α β hα hβ i₀ v
  change (D).matrix ((j) (Q).grading) = _ at hm
  change (D₁).matrix ((j₁) (Q₁).grading) = _ at hn
  change (D).matrix ((j) y) = _ at hk
  rw [hm,hn,hk]
  apply d.extend_diagonal
  · intro i hi
    exact if_pos ((hsel i).mpr hi)
  · intro i hi
    exact if_neg (fun h ↦ hi ((hsel i).mp h))

end ClassicalFPP.SectionFive.Contents
