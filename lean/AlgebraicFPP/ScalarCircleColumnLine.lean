import SharedGK.Modules.Basic
import ClassicalFPP.RationalTwist
import ClassicalFPP.SectionFourLemma47DiagonalCoordinate
import ClassicalFPP.DiagonalLaurentPointRestriction

noncomputable section
open Langlands.HarishChandra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open ABPTV RationalComodule

namespace ABPTV.ScalarCircle
open Langlands.LinearAlgebraicGroups

open TauCeti.Comodule TauCeti.GeneralLinear
local notation "T" => DiagonalLaurentCoordinate (Fin 1)

/-- The scalar one-parameter subgroup of the general linear group. -/
theorem scalar_coordinates (n : ℕ) :
    ∃ r : coordinateHopfAlgebra ℂ n →ₐc[ℂ] T,
      ∀ (z : Fin 1 → ℂˣ) i j,
        SectionFour.diagonalLaurentEvaluation 1 z (r (genericMatrix ℂ n i j)) =
        (z 0 : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  let β : Fin 1 → ℤ := fun _ ↦ 1
  let χ : GroupLike ℂ T :=
    ⟨diagonalLaurentMonomial β,AddMonoidAlgebra.isGroupLikeElem_single_one β⟩
  let c : TauCeti.Comodule ℂ T (Fin n → ℂ) :=
    letI : TauCeti.Comodule ℂ T (Fin n → ℂ) := TauCeti.Comodule.trivial
    RationalComodule.twist χ
  have hc (v) : c.coact v = v ⊗ₜ[ℂ] diagonalLaurentMonomial β := by
    change shift (Fin n → ℂ) (χ : T) (v ⊗ₜ[ℂ] (1 : T)) = _
    rw [shift,LinearMap.lTensor_tmul]
    change v ⊗ₜ[ℂ] (1 * (χ : T)) = _
    rw [one_mul]
  letI := c
  let b := Pi.basisFun ℂ (Fin n)
  refine ⟨coordinateBialgHom (H := T) b,fun z i j ↦ ?_⟩
  rw [genericMatrix_apply,coordinateBialgHom_X,coefficientMatrix_apply,matrixCoefficient_def]
  change SectionFour.diagonalLaurentEvaluation 1 z
    (TensorProduct.lid ℂ T ((b.coord i).rTensor T (c.coact (b j)))) = _
  rw [hc,LinearMap.rTensor_tmul,TensorProduct.lid_tmul,map_smul,
    SectionFour.diagonalLaurentEvaluation_monomial,Fin.prod_univ_one]
  simp [β,Matrix.one_apply,Finsupp.single_apply,mul_comm,eq_comm]

end ABPTV.ScalarCircle
end ClassicalFPP
