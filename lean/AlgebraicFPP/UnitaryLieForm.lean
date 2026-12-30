import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryDefiningColumns
import AlgebraicFPP.PairLiePullback
import ClassicalFPP.SectionSixUnitaryComplexification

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

variable (D : Matrix (Fin (p+q)) (Fin (p+q)) ℝ)
  (hDstar : star (D.map (algebraMap ℝ ℂ)) = D.map (algebraMap ℝ ℂ))
  (hD : D.map (algebraMap ℝ ℂ) * D.map (algebraMap ℝ ℂ) = 1)
local notation "U" => unitaryComplexificationEquiv D hDstar hD

/-- The algebraic pair with real Lie algebra the skew-adjoint endomorphisms of
the form with matrix `D` and compact factor the product of the two unitary groups.
The two blocks are ordered as the positive and negative summands of the form. -/
abbrev unitaryPair : HarishChandraPair (R).K (ℂ ⊗[ℝ] unitarySignatureLie D) :=
  changeLie (R).pair U

theorem unitaryPair_columns :
    IsGKModule (unitaryPair p q D hDstar hD) (unitaryColumns p q) (columns (U).toLieHom) :=
  changeLie_module (R).pair U (unitaryColumns_pair p q)

theorem unitaryPair_real (x : unitarySignatureLie D) :
    U (1 ⊗ₜ[ℝ] x) ∈ unitarySignatureLie D := by
  rw [unitaryComplexificationEquiv_tmul,one_smul]
  exact x.property

end ABPTV.ScalarCircle
end ClassicalFPP
