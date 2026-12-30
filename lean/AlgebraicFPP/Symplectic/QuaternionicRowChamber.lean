import AlgebraicFPP.Symplectic.SymplecticChamber
import AlgebraicFPP.Symplectic.RowChamber
import ClassicalFPP.SectionFiveQuaternionicStandardPositive
import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveQuaternionicWeightCoordinates

/-! Compact Cartan elements whose two rows are strictly decreasing and positive. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive.LowerAxes

variable {p q : ℕ}
local notation "T" => originalQuaternionicCompactCartan p q
local notation "H" => minusculeCartan (I := Fin p)
local notation "J" => minusculeCartan (I := Fin q)
local notation "F" => originalQuaternionicCompactCartanEquiv p q

private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin p) (Fin q))) :=
  isKilling_complexification

def compact_diagonal (a : Fin p ⊕ Fin q → ℝ) : T :=
  (F).symm (symplecticDiagonalParameter (fun i ↦ a (.inl i)),
    symplecticDiagonalParameter (fun i ↦ a (.inr i)))

theorem compact_diagonal_coordinates (a : Fin p ⊕ Fin q → ℝ) (i : Fin p ⊕ Fin q) :
    (originalQuaternionicCompactCartanBasis p q).repr (compact_diagonal a) i = (a i : ℂ) := by
  rw [originalQuaternionicCompactCartanBasis_repr]
  cases i with
  | inl i =>
    change minusculeCartanEquiv ((F) (compact_diagonal a)).1 i = _
    rw [compact_diagonal, (F).apply_symm_apply, symplecticDiagonalParameter_coordinates]
  | inr i =>
    change minusculeCartanEquiv ((F) (compact_diagonal a)).2 i = _
    rw [compact_diagonal, (F).apply_symm_apply, symplecticDiagonalParameter_coordinates]

theorem compact_diagonal_positive {a : Fin p ⊕ Fin q → ℝ} (ha : PositiveRows a) :
    positiveRootSubalgebra T (compact_diagonal a) =
      positiveRootSubalgebra T (originalQuaternionicStandardPositiveElement p q) := by
  let X := symplecticDiagonalParameter (fun i ↦ a (.inl i))
  let Y := symplecticDiagonalParameter (fun i ↦ a (.inr i))
  let W := originalQuaternionicCompactWeightEquiv p q
  have he (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) :
      W (α, β) (compact_diagonal a) = α X + β Y := by
    change α ((F) ((F).symm (X,Y))).1 + β ((F) ((F).symm (X,Y))).2 = _
    rw [(F).apply_symm_apply]
  have hx : positiveRootSubalgebra H X =
      positiveRootSubalgebra H (minusculeStandardPositiveElement p) :=
    strict_diagonal_positive _ ha.left (fun i ↦ ha.pos (.inl i))
  have hy : positiveRootSubalgebra J Y =
      positiveRootSubalgebra J (minusculeStandardPositiveElement q) :=
    strict_diagonal_positive _ ha.right (fun i ↦ ha.pos (.inr i))
  apply LieSubalgebra.toSubmodule_injective
  rw [originalQuaternionicStandardPositiveSubalgebra,← hx,← hy]
  exact positiveRootSubalgebra_parts _ H J
    (originalQuaternionicCompactLieEquiv p q).toLinearEquiv W
    (compact_diagonal a) X Y he (originalQuaternionicCompactRootSpace_iff p q)

end ClassicalFPP.SectionFive.LowerAxes
