import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneActualCoroot

/-! Killing duality for the relative coroot and evaluation on a parabolic character. -/
noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
namespace SplitMatrices
variable (F : SplitMatrices P r J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] {F} {β : (Fin r → ℝ) → ℝ}
    (hs : ∀ i, F.axis i ≠ 0)
    (ho : ∀ i j, i ≠ j → killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis j) = 0)
    {n : ℂ} (hn : ∀ i, killingForm ℂ (ℂ ⊗[ℝ] g) (F.axis i) (F.axis i) = n)

include ho hn in
theorem pairing (x y : Fin r → ℝ) :
    κ (F.H x) (F.H y) = (∑ i, ((x i:ℂ) * (y i:ℂ))) * n := by
  rw [F.expand x,F.expand y,map_sum (killingForm ℂ (G)),LinearMap.sum_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [map_smul (killingForm ℂ (G)),LinearMap.smul_apply,map_smul,hn i,smul_eq_mul,smul_eq_mul,mul_assoc]
  intro j _ hj
  rw [map_smul (killingForm ℂ (G)),LinearMap.smul_apply,map_smul,ho i j hj.symm,smul_zero,smul_zero]

include ho hn in
theorem Joint.killing_dual (h : F.Joint β) (z : Fin r → ℝ) :
    κ (F.H z) (F.H (corootOf β)) = ((2 / squareNorm β * β z : ℝ):ℂ) * n := by
  rw [pairing ho hn,← h.evaluate z,Finset.mul_sum,Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold corootOf
  push_cast
  ring

include hs ho hn in
theorem Joint.parabolic_value (h : F.Joint β) {w : Fin r → ℝ} (hw : 0 < β w)
    (k : ℝ) (z : Fin r → ℝ) :
    (k:ℂ) * n⁻¹ * κ (F.H z) (F.H (corootOf β)) =
      ((k * (2 / squareNorm β) * β z:ℝ):ℂ) := by
  obtain ⟨i,hi⟩ : ∃ i, vectorOf β i ≠ 0 := by
    by_contra! hz
    rw [← h.evaluate w] at hw
    simp [hz] at hw
  have hn₀ : n ≠ 0 := (hn i) ▸ F.length_ne hs i
  rw [h.killing_dual ho hn,mul_mul_mul_comm,inv_mul_cancel₀ hn₀,mul_one]
  simp only [Complex.ofReal_mul,mul_assoc]

#print axioms Joint.parabolic_value
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
