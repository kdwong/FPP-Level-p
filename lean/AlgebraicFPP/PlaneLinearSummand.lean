import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeviCoordinates
import AlgebraicFPP.PlaneCentralBlock
import AlgebraicFPP.PlanePositiveFrame
import AlgebraicFPP.PlaneFixedFace

/-! The general linear summand of the centralizer of the deformed exponent. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 720000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
local notation "G" => ℂ ⊗[ℝ] g
local notation "C" => ℂ ⊗[ℝ] A

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
local notation "Z" H:arg => SRV.elementCentralizer H
local notation "M" H:arg => splitLevi P H
local notation "B" H:arg => rationalStabilizerCoordinate P.adjoint H
local notation "u" H:arg => rationalStabilizerRestriction P.adjoint H

open PlaneRotation PairedLines Axes Matrix
variable {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {Q : Matrix J J ℂ} {R : PairedLines (Fin r × Bool) J} {F : SplitMatrices P r J}


open SignedOrder
namespace OrthogonalPlanes
variable (W : OrthogonalPlanes F R Q) (S : Signed R Q 1)
  {n : ℕ} {y : Fin r → ℝ} (b : Fin n ↪ Fin r)
  (hy : ∀ i, 0 ≤ y i) (hb : ∀ i, i ∈ Set.range b ↔ 0 < y i)

local notation "H" => F.H y
local notation "L" => F.L.comp (Z (H)).incl
local notation "U" => (S.onList b).pair.frame
local notation "D" => planeDiagonal (y ∘ b)


include W hy hb
theorem summand_image (X : Matrix J J ℂ) :
    (∃ Y, (L) Y = X) ↔ X ∈ skewAdjointMatricesLieSubalgebra Q ∧ ⁅(U).gl (D),X⁆ = 0 := by
  rw [S.gl_grade b _ (fun i hi ↦ (hy i).antisymm' (le_of_not_gt (mt (hb i).mpr hi)))]
  exact W.image y X

theorem summand_commutes (X : SRV.elementCentralizer (F.H y)) :
    ⁅(U).gl 1,(L) X⁆ = 0 :=
  S.commutes b hy hb _ (((W.image y _).mp ⟨X,rfl⟩).2)

def linearSummand :
    DirectFactor (SRV.elementCentralizer (F.H y)) (SRV.elementCentralizer (D)) :=
  (U).summand (L) (D) (fun _ _ e ↦ Subtype.ext (F.faithful e))
    (W.summand_image S b hy hb) (W.summand_commutes S b hy hb)

local notation "D₀" => W.linearSummand S b hy hb

theorem summand_map (X : SRV.elementCentralizer (D)) :
    (L) ((D₀).embed X) = (U).gl X.val :=
  (U).liftBlock_val (L) (D) (fun _ _ e ↦ Subtype.ext (F.faithful e))
    (W.summand_image S b hy hb) X

theorem summand_fst (Y : SRV.elementCentralizer (H)) :
    ((D₀).fst Y).val = (U).restrict (F.L Y.val) := rfl

def relativeGrade (d : Grade r) : SRV.elementCentralizer (D) :=
  ⟨planeDiagonal (d.val ∘ b),by
    change ⁅(D),planeDiagonal (d.val ∘ b)⁆ = 0
    rw [Ring.lie_def,planeDiagonal,planeDiagonal,diagonal_mul_diagonal,
      diagonal_mul_diagonal,sub_eq_zero]
    congr 1
    funext i
    exact mul_comm _ _⟩

theorem summand_face (d : Grade r) :
    ((D₀).embed (relativeGrade (y := y) b d)).val = F.H (face y d) := by
  have e : face y d ∘ b = d.val ∘ b := by
    funext i
    exact if_neg ((hb _).mp (Set.mem_range_self i)).ne'
  apply F.faithful
  change (L) _ = _
  rw [W.summand_map,W.grade,← S.gl_grade b (face y d) (fun i hi ↦
    if_pos (le_antisymm (le_of_not_gt (mt (hb i).mpr hi)) (hy i))),e]
  rfl

#print axioms linearSummand
#print axioms summand_face
end OrthogonalPlanes
end ClassicalFPP.OrdinaryGrading
