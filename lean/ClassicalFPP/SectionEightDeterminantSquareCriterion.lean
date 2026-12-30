import ClassicalFPP.SectionEightDeterminantSquare
import AlgebraicFPP.ConnectedCharacterDifferential

/-! The criterion for the determinant and half-determinant types on the given group. -/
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

open Multiplicative
open private ClassicalFPP.SectionSix.groupLikeTangentHom
  from ClassicalFPP.SectionSixBorelCharacterTangent
namespace StarCoordinates
variable (C : StarCoordinates D n) (p : DefiningProjection P C.phi)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (hK : ∀ z : ℂ ⊗[ℝ] A, z*z = z → z = 0 ∨ z = 1)

include hA hK in
/-- This criterion uses the determinant of the given compact group,
including the kernel of its projection to the linear group. -/
theorem determinant_square_iff (η : GroupLike ℂ (ℂ ⊗[ℝ] A)) :
    η ^ (2:ℕ) = C.compactDeterminant p ^ t ↔
      ∀ Z, C.determinantTrace ((t:ℂ)/2) (P.inclusion Z) =
        tangentFunctional (A₁) Z (η : A₁) := by
  refine ⟨C.determinant_square_differential p,fun h ↦ ?_⟩
  haveI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ (A₁)) :=
    FiniteDimensional.of_injective P.compactTangentEquiv.symm.toLinearMap
      P.compactTangentEquiv.symm.injective
  apply groupLike_eq_of_differential hA hK
  intro Z
  let F := ClassicalFPP.SectionSix.groupLikeTangentHom Z
  change (F (η ^ (2:ℕ))).toAdd = (F (C.compactDeterminant p ^ t)).toAdd
  rw [map_pow,map_zpow,toAdd_pow,toAdd_zpow]
  change (2:ℕ) • tangentFunctional (A₁) Z (η : A₁) =
    t • tangentFunctional (A₁) Z (C.compactDeterminant p : A₁)
  have he : C.compactDeterminant p ^ (2:ℕ) = C.compactDeterminant p ^ (2:ℤ) := by
    norm_num
  rw [← h,← C.determinant_square_differential p he,two_smul,zsmul_eq_mul]
  simp only [determinantTrace,LinearMap.smul_apply,smul_eq_mul,Int.cast_ofNat]
  ring

variable [P.pairCoordinates.Presentation]

include hA hK in
/-- A constant compact highest weight is equivalent to realization
by a character whose square is the prescribed integral determinant. -/
theorem determinant_type_exists_iff (hn : 2 ≤ n) (ht : -1 ≤ t ∧ t ≤ 1) :
    (∃ μ : CompactType A, D.IsHighestWeight μ (C.weight (fun _ ↦ t))) ↔
      ∃ η : GroupLike ℂ (ℂ ⊗[ℝ] A), η ^ (2:ℕ) = C.compactDeterminant p ^ t := by
  constructor
  · rintro ⟨μ,hμ⟩
    obtain ⟨_,η,_,hd⟩ := (determinant_longest hn ht).toRetains.determinant_character
      C hA hK hμ
    exact ⟨η,(C.determinant_square_iff p hA hK η).mpr hd⟩
  rintro ⟨η,hη⟩
  exact ⟨_,C.determinant_highest hn ht η (C.determinant_square_differential p hη)⟩

end StarCoordinates

end ClassicalFPP.SectionEight
