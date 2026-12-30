import AlgebraicFPP.OrientedUnitaryAxes
import AlgebraicFPP.UnitaryAngularWeight

/-! The angular character is constant on the intersection of a
unitary block with either one of the compact rows. -/
noncomputable section
open Module Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.SectionSix
open CompactFactor SectionFour

variable {a b ε δ : ℕ} (s : PlaneSigns a b ε δ)
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "opp" => orthogonalCompactOpposite (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "Ix" => Fin a ⊕ Fin b
local notation "dC" => @signatureCartanDiagonalCoordinate (Fin ε) (Fin a) (Fin δ) (Fin b)

variable {p q : ℕ} {α : Weight a} {β : Weight b} {t z : ℝ}
  (R : GradedRows α β ε δ t z p q)
local notation "c₀" => orthogonalRowColor (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "y₁" => (fun i : Fin p ↦ finSumFinEquiv (Sum.inl i : Fin p ⊕ Fin q))
local notation "y₂" => (fun j : Fin q ↦ finSumFinEquiv (Sum.inr j : Fin p ⊕ Fin q))
local notation "c₁" => ((c₀) ∘ s.unitaryAxis R)

namespace PlaneSigns


theorem unitaryAxis_angular (d : UnitaryBlockDatum p q) (i j : Fin (p+q))
    (hc : (c₁) i = (c₁) j) (hd : d.coordinateBlock i = d.coordinateBlock j) :
    d.angularWeight (finSumFinEquiv.symm i) = d.angularWeight (finSumFinEquiv.symm j) := by
  obtain ⟨i|i,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective i
    <;> obtain ⟨j|j,rfl⟩ := (finSumFinEquiv : Fin p ⊕ Fin q ≃ Fin (p+q)).surjective j
  · simp only [UnitaryBlockDatum.coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inl] at hd
    simp only [Equiv.symm_apply_apply,UnitaryBlockDatum.angularWeight,Sum.elim_inl,hd]
  · rw [s.unitaryAxis_top R,s.unitaryAxis_bottom R] at hc
    contradiction
  · rw [s.unitaryAxis_top R,s.unitaryAxis_bottom R] at hc
    contradiction
  simp only [UnitaryBlockDatum.coordinateBlock,Equiv.symm_apply_apply,Sum.elim_inr] at hd
  simp only [Equiv.symm_apply_apply,UnitaryBlockDatum.angularWeight,Sum.elim_inr,hd]

end PlaneSigns
end ClassicalFPP.SectionSix
