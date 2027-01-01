import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagData
import AlgebraicFPP.SphericalStabilizer
import ClassicalFPP.SectionSixSplitAxes

/-! The scalar coordinates are the orthogonal projection to the split centre. -/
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

def embed : (Fin R.blockNumber → ℂ) →ₗ[ℂ] G :=
  (Pi.basisFun ℂ (Fin R.blockNumber)).constr ℂ M.F.axis

@[simp] theorem embed_single (i : Fin R.blockNumber) :
    M.embed (Pi.single i 1) = M.F.axis i := by
  rw [embed,← Pi.basisFun_apply ℂ (Fin R.blockNumber) i,Basis.constr_basis]

theorem embed_sum (u : Fin R.blockNumber → ℂ) :
    M.embed u = ∑ i, u i • M.F.axis i := by
  conv => lhs; rw [← (Pi.basisFun ℂ _).sum_repr u]
  simp only [map_sum,map_smul,Pi.basisFun_repr,Pi.basisFun_apply,embed_single]

theorem embed_block (i : R.Blocks) :
    M.embed (R.scalarCoordinates.symm (Pi.single i 1)) = M.F.axis (R.slot i) := by
  rw [← M.embed_single]
  congr 1
  funext j
  obtain ⟨k,rfl⟩ := R.slot.surjective j
  change (Pi.single i 1 : R.Blocks → ℂ) (R.slot.symm (R.slot k)) = _
  simp only [Equiv.symm_apply_apply,Pi.single_apply,Equiv.apply_eq_iff_eq]

theorem dual_eval (a : Grade R.blockNumber) (X : G) (i : Fin R.blockNumber) :
    κ (M.F.axis i) (M.embed ((M.dual a).coordinates X)) = κ (M.F.axis i) X := by
  rw [M.embed_sum,map_sum,Finset.sum_eq_single i]
  · rw [map_smul,smul_eq_mul]
    change κ (_ • M.F.axis i) X * _ = _
    rw [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_comm,mul_inv_cancel_left₀ (M.F.length_ne M.nz _)]
  · intro j _ ne
    rw [map_smul,M.perpendicular i j ne.symm,smul_zero]
  · simp

theorem orthogonal_project (a : Grade R.blockNumber) (X : G) (y : Fin R.blockNumber → ℂ) :
    κ X (M.embed y) = κ (M.embed ((M.dual a).coordinates X)) (M.embed y) := by
  rw [LieModule.traceForm_comm ℂ (G) (G) X,
    LieModule.traceForm_comm ℂ (G) (G) (M.embed ((M.dual a).coordinates X)),
    M.embed_sum y,map_sum, LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,dual_eval]

#print axioms orthogonal_project
end BlockAxes
end ClassicalFPP.OrdinaryGrading
