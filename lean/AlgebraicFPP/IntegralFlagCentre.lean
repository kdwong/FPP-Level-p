import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagSplit

/-! The real structure of the space of block scalars. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]

namespace BlockAxes
variable {R : IntegralDatum} (M : BlockAxes P R J)
local notation "G" => ℂ ⊗[ℝ] g
local notation "κ" => killingForm ℂ (G)

theorem embed_coord (i : Fin R.blockNumber) (u : Fin R.blockNumber → ℂ) :
    κ (M.F.axis i) (M.embed u) = u i * κ (M.F.axis i) (M.F.axis i) := by
  rw [M.embed_sum,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,smul_eq_mul]
  · intro j _ ne
    rw [map_smul,M.perpendicular i j ne.symm,smul_zero]
  · simp

theorem embed_injective : Function.Injective M.embed := by
  intro u v e
  funext i
  apply mul_right_cancel₀ (M.F.length_ne M.nz i)
  rw [← M.embed_coord,← M.embed_coord,e]

theorem embed_noncompact (u : Fin R.blockNumber → ℂ) : M.embed u ∈ P.p := by
  rw [M.embed_sum]
  exact P.p.sum_mem fun i _ ↦ P.p.smul_mem _ (M.F.axis_anti i)

theorem embed_real (u : Fin R.blockNumber → ℂ) :
    complexificationConjugation g (M.embed u) ∈ LinearMap.range M.embed := by
  refine ⟨fun i ↦ star (u i),?_⟩
  rw [M.embed_sum,M.embed_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [complexificationConjugation_smul, show complexificationConjugation g (M.F.axis i) = M.F.axis i from M.F.real _] <;> rfl

theorem embed_grading (u : Fin R.blockNumber → ℝ) :
    M.embed (fun i ↦ (u i : ℂ)) = M.F.H u := by
  rw [M.embed_sum, M.F.expand]

#print axioms embed_real
end BlockAxes
end ClassicalFPP.OrdinaryGrading
