import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiningColumns

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open SectionSix TauCeti.GeneralLinear Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxRecDepth 2048
variable (p q : ℕ)
local notation "B" => ℂ ⊗[ℝ] CompactUnitaryFactorAlgebra p q
local notation "I" => Fin (p+q)
local notation "V" => Fin (p+q) → ℂ
local notation "R" => compactUnitaryMatrixPresentation p q

abbrev blockPoints : (R).K ≃* UnitaryCompactMatrixGroup p q :=
  (R).pointsEquiv.trans (compactUnitaryFactorCoordinates p q).points

theorem unitaryColumns_blocks (k : (R).K) :
    arrayOf (unitaryColumns p q k) =
      unitaryBlockDiagonal (blockPoints p q k).1.val (blockPoints p q k).2.val := by
  rw [unitaryColumns_apply, compactUnitaryFactorUniversal_coordinate_entries]
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  change (R).point k (fromBlocks _ _ _ _ (finSumFinEquiv.symm (finSumFinEquiv i))
    (finSumFinEquiv.symm (finSumFinEquiv j))) =
    fromBlocks _ _ _ _ (finSumFinEquiv.symm (finSumFinEquiv i))
      (finSumFinEquiv.symm (finSumFinEquiv j))
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  cases i <;> cases j
  · exact ((compactUnitaryFactorCoordinates p q).topEvaluation ((R).pointsEquiv k) _ _).symm
  · exact map_zero ((R).point k)
  · exact map_zero ((R).point k)
  · exact ((compactUnitaryFactorCoordinates p q).bottomEvaluation ((R).pointsEquiv k) _ _).symm

theorem unitaryColumns_image (X : Module.End ℂ V) :
    (∃ k, unitaryColumns p q k = X) ↔ ∃ b : UnitaryCompactMatrixGroup p q,
      unitaryBlockDiagonal b.1.val b.2.val = arrayOf X := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨_,(unitaryColumns_blocks p q k).symm⟩
  · rintro ⟨b,hb⟩
    obtain ⟨k,rfl⟩ := (blockPoints p q).surjective b
    exact ⟨k,LinearMap.toMatrixAlgEquiv'.injective ((unitaryColumns_blocks p q k).trans hb)⟩

theorem unitaryColumns_scalars (t : ℂˣ) :
    ∃ k, unitaryColumns p q k = (t : ℂ) • 1 := by
  let c (m : ℕ) : GeneralLinearGroup (Fin m) ℂ :=
    Units.map (algebraMap ℂ (Matrix (Fin m) (Fin m) ℂ)).toMonoidHom t
  have hc (m) : (c m).val = (t : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    Algebra.algebraMap_eq_smul_one _
  apply (unitaryColumns_image p q _).mpr
  refine ⟨(c p,c q),?_⟩
  change unitaryBlockDiagonal (c p).val (c q).val = LinearMap.toMatrixAlgEquiv' _
  rw [hc,hc,map_smul,map_one]
  ext i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;>
    simp [unitaryBlockDiagonal,submatrix_apply, Matrix.one_apply]
  all_goals
    intro he
    have hz := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hz
    omega

end ABPTV.ScalarCircle
end ClassicalFPP
