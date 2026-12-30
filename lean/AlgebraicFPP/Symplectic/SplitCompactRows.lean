import ClassicalFPP.UnitaryBlockInduction
import AlgebraicFPP.UnitaryAngularWeight
import ClassicalFPP.SectionFourOriginalEigenCoordinates
import ClassicalFPP.UnitaryMatrixCoordinates

/-! Block diagonal matrices commute with the signature and the angular weight is constant on each compact block. -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
namespace ClassicalFPP.SectionFour.LevelRefinement

open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {p q : ℕ}
local notation "e" => (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin (p+q))
local notation "ε" => fun i : Fin (p+q) ↦ (compactFactorSigns p q i : ℂ)

theorem signed_blocks_commute (A : Matrix (Fin p) (Fin p) ℂ)
    (B : Matrix (Fin q) (Fin q) ℂ) :
    ⁅diagonal (ε),unitaryBlockDiagonal A B⁆ = 0 := by
  rw [Ring.lie_def,sub_eq_zero]
  ext i k
  rw [diagonal_mul,mul_diagonal]
  cases hi : (e).symm i <;> cases hk : (e).symm k <;>
    simp [compactFactorSigns,compactFactorSignedLevel,unitaryBlockDiagonal,hi,hk]

theorem angular_on_signed_block (d : UnitaryBlockDatum p q) (i k : Fin (p+q))
    (hb : d.coordinateBlock i = d.coordinateBlock k) (he : (ε) i = (ε) k) :
    d.angularWeight ((e).symm i) = d.angularWeight ((e).symm k) := by
  cases hi : (e).symm i <;> cases hk : (e).symm k <;>
    norm_num [compactFactorSigns,compactFactorSignedLevel,hi,hk] at he
  all_goals
    simp only [UnitaryBlockDatum.coordinateBlock,UnitaryBlockDatum.angularWeight,
      hi,hk,Sum.elim_inl,Sum.elim_inr] at hb ⊢
    rw [hb]

end ClassicalFPP.SectionFour.LevelRefinement
