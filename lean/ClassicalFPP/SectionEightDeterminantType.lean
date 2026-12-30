import ClassicalFPP.SectionEightDeterminantSites
import ClassicalFPP.SectionEightFullDeterminantCharacter
import AlgebraicFPP.CoveringCharacter
import ClassicalFPP.TrivialRationalCompactType

/-! The highest weight of the determinant line from its differential. -/
noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open RationalComodule SectionFive
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P}
  {n : ℕ} {t : ℤ}
local notation "A₁" => ℂ ⊗[ℝ] A

/-- The compact line with group character given by the group-like
element $η$ of the compact coordinate algebra. -/
abbrev characterType (η : GroupLike ℂ (ℂ ⊗[ℝ] A)) : CompactType A :=
  (trivialRationalCompactType A).translated η

theorem characterType_coact (η : GroupLike ℂ (ℂ ⊗[ℝ] A)) (v : Fin 1 → ℂ) :
    (characterType η).action.coact v = v ⊗ₜ[ℂ] (η : A₁) := by
  change shift (Fin 1 → ℂ) (η : A₁) (v ⊗ₜ[ℂ] (1 : A₁)) = _
  rw [shift,LinearMap.lTensor_tmul]
  simp

namespace StarCoordinates
variable (C : StarCoordinates D n)

/-- A compact character with the prescribed determinant differential
has constant highest weight, on either the linear or covering group. -/
theorem determinant_highest (hn : 2 ≤ n) (ht : -1 ≤ t ∧ t ≤ 1)
    (η : GroupLike ℂ (ℂ ⊗[ℝ] A))
    (hη : ∀ Z, C.determinantTrace ((t:ℂ)/2) (P.inclusion Z) =
      tangentFunctional (A₁) Z (η : A₁)) :
    D.IsHighestWeight (characterType η) (C.weight (fun _ ↦ t)) := by
  obtain ⟨_,v,hv,_,hu⟩ := D.exists_highestWeight (characterType η)
  refine ⟨v,hv,?_,hu⟩
  intro H
  change LinearMap.tensorComponent (tangentFunctional (A₁) (P.compactTangentEquiv H.val))
    ((characterType η).action.coact v) = C.weight (fun _ ↦ t) H • v
  rw [characterType_coact,LinearMap.tensorComponent_tmul,← hη,
    P.compactTangentEquiv_inclusion,C.determinant_diagonal,
    (determinant_longest hn ht).toRetains.weight_trace C]

end StarCoordinates

end ClassicalFPP.SectionEight
