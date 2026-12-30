import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisComplex
import AlgebraicFPP.UnitaryGeneratorAction

/-! Change of basis for the matrix of generators and the two specified rows. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1401000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
open UnitarySection UnitaryBlockDatum UnitaryRows
local notation "J" => d.DefiniteAxis
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y) (v : Y) (f : Y →ₗ[ℂ] ℂ)
open SpectralPolynomial.MatrixUnit
variable [Module ℝ Y] [IsScalarTower ℝ ℂ Y] [SMulCommClass ℂ ℝ Y]
open Polynomial Finset
local notation "EndY" => Module.End ℂ Y
local notation "E₀" => Q.complexAxes ρ
local notation "E₁" => Q.complexShift ρ

open scoped Matrix
local notation "L" => Q.axisColumnsᵀ
local notation "N" => Q.axisDualsᵀ
local notation "ι₁" => algebraMap ℂ (Module.End ℂ Y)

theorem columns_duals_transpose (hd : d.IsValid) : L * N = 1 := by
  rw [← transpose_mul,Q.axisDuals_columns hd,transpose_one]

theorem duals_columns_transpose (hd : d.IsValid) : N * L = 1 := by
  rw [← transpose_mul,Q.axisColumns_duals hd,transpose_one]

theorem axes_similarity :
    Q.complexAxes ρ = (L).map (ι₁) * C.generatorMatrix ρ * (N).map (ι₁) := by
  refine Matrix.ext fun i j ↦ ?_
  change ρ (Q.axisUnit i j) = _
  rw [C.generator_expansion (Q.axisUnit i j)]
  simp only [Matrix.mul_apply,Finset.sum_mul,Matrix.map_apply,transpose_apply,map_sum,
    map_smul,Q.axis_basis_entry,generatorMatrix]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [Algebra.smul_def,map_mul,mul_assoc]
  rw [← (Algebra.commutes (Q.axisDuals j b) (ρ (C.generatorUnit a b)))]
  exact (mul_assoc _ _ _).symm

theorem shifted_similarity (hd : d.IsValid) :
    Q.complexShift ρ = (L).map (ι₁) * C.normalizedMatrix ρ * (N).map (ι₁) := by
  rw [complexShift,normalizedMatrix,Q.axes_similarity ρ,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← Matrix.map_mul,Q.columns_duals_transpose hd,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- In the original basis the upper row has the label false, so its
label as a definite axis is true. -/
def originalRows (d : UnitaryBlockDatum p q) (r : Bool) :
    Decomposition (I) (Fin d.length) :=
  ⟨d.coordinateBlock,fun i ↦ decide ((!(row p q i)) = r)⟩

theorem axes_respect (hd : d.IsValid) (r : Bool) (i : Fin d.length) (s : Bool) :
    Respects L ((originalRows d r).rowSet i s) ((d.axisDecomposition r).rowSet i s) := by
  intro a x hx
  obtain ⟨hk,hr⟩ := Q.axisColumns_support hd a x hx
  simp only [Decomposition.mem_row,originalRows,axisDecomposition,hk,hr]

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
