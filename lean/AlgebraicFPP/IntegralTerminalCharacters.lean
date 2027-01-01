import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralTerminalZero
import AlgebraicFPP.IntegralTerminalGrade

/-! The initial character and the direction of the deformation under the terminal reflection. -/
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
open SectionSix SectionSeven.Axes OrdinaryInduction SectionSeven
attribute [local instance 100] LieRing.ofAssociativeRing

open SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

local notation "G" => ℂ ⊗[ℝ] g

variable (e : (ℂ ⊗[ℝ] g) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] g))

namespace SplitMatrices
variable (F : SplitMatrices P r J)

theorem turn_grading (a : Grade r) (k : Fin r)
    (hf : ∀ i, e (F.axis i) = if i = k then - F.axis i else F.axis i) :
    e (F.H a.val) = F.H (turnLast a k).val := by
  rw [F.expand,F.expand,map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [map_smul,hf]
  by_cases hi : i = k <;> simp [turnLast,hi]

theorem fixes_parameter (z : Fin r → ℝ) (hf : ∀ i, z i ≠ 0 → e (F.axis i) = F.axis i) :
    e (F.H z) = F.H z := by
  rw [F.expand,map_sum]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  by_cases hi : z i = 0
  · simp [hi]
  rw [map_smul,hf _ hi]

end SplitMatrices

namespace BlockAxes
variable {R : IntegralDatum} (M : BlockAxes P R J)
    (a : Grade R.blockNumber) {I : Finset (Fin R.f)}

theorem preserves_determinant {z : Fin R.blockNumber → ℝ} (hz : e (M.F.H z) = M.F.H z)
    (X : G) : R.determinantParameter z ((M.dual a).coordinates (e X)) =
      R.determinantParameter z ((M.dual a).coordinates X) := by
  rw [M.character,M.character]
  conv_lhs => rw [←hz,killingForm_of_equiv_apply]

local notation "ν" => R.parameterAt R.scalarCoordinates R.x
local notation "ξ" => R.lineDirection R.scalarCoordinates I
local notation "π" => (M.dual a).coordinates

theorem preserves_line (hf : ∀ i, R.exponents i ≠ 0 ∨ i ∈ R.movingBlocks I →
      e (M.F.axis i) = M.F.axis i)
    (X : G) : ν (π (e X)) = ν (π X) ∧ ξ (π (e X)) = ξ (π X) := by
  have h₀ := M.preserves_determinant e a
    (M.F.fixes_parameter e R.exponents (fun i hi ↦ hf i (.inl hi))) X
  rw [R.determinant_initial] at h₀
  refine ⟨h₀,?_⟩
  let t : Ray := ⟨1,Set.mem_Ici.mpr zero_le_one⟩
  have ht : e (M.F.H (line R.exponents (R.movingBlocks I) t)) =
      M.F.H (line R.exponents (R.movingBlocks I) t) := by
    apply M.F.fixes_parameter e
    intro i hi
    apply hf i
    by_cases h : i ∈ R.movingBlocks I
    · exact .inr h
    exact .inl (by simpa [line,move,h] using hi)
  have h₁ := M.preserves_determinant e a ht X
  rw [R.determinant_ray] at h₁
  simpa only [t,Complex.ofReal_one,one_smul,LinearMap.add_apply,h₀,add_right_inj] using h₁

#print axioms preserves_line
end BlockAxes
end ClassicalFPP.OrdinaryGrading
