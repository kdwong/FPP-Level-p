import AlgebraicFPP.UnitaryAxisSimilarity
import AlgebraicFPP.UnitaryAxisPositive

/-! Transfer of the sign calculation to the original universal enveloping algebra. -/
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

local notation "σ" => UniversalEnvelopingAlgebra.lift ℂ ρ
local notation "U" => UniversalEnvelopingAlgebra ℂ g

theorem contraction_original (hd : d.IsValid) (r : Bool) (i j : Fin d.length) (P' : ℝ[X]) :
    contraction (Q.complexShift ρ) ((d.axisDecomposition r).rowSet i false)
      ((d.axisDecomposition r).rowSet j true) P' P' =
    σ (C.rowProduct ((originalRows d r).rowSet i false) ((originalRows d r).rowSet j true) P') := by
  rw [C.rowProduct_action ρ,Q.shifted_similarity ρ hd]
  exact complex_similarity (Q.columns_duals_transpose hd) (Q.duals_columns_transpose hd)
    (Q.axes_respect hd r i false) (Q.axes_respect hd r j true) _ _ _

/-- The coefficient of the universal endomorphism on the highest
compact vector, before the sign of the noncompact adjoint is inserted. -/
def weightedProduct (C : UnitaryMatrixCoordinates F) (d : UnitaryBlockDatum p q)
    (r : Bool) (w : Fin d.length → Fin d.length → ℝ) (P' : ℝ[X]) : U :=
  ∑ i, ∑ j, (w i j : ℂ) • C.rowProduct
    ((originalRows d r).rowSet i false) ((originalRows d r).rowSet j true) P'

variable {Q ρ v f}

theorem AxisEvaluation.positive_original (h : Q.AxisEvaluation ρ v f) (hd : d.IsValid)
    (hu : ∀ x, Q.AngularEigen ρ x → ∃ c : ℂ, x = c • v)
    (H : g) (he : C.lie H = heightMatrix d)
    {s : ℂ} (hv : ρ H v = s • v)
    (hz : ∀ t : ℂ, t.re < s.re → ∀ y : Y, ρ H y = t • y → y = 0)
    {r : Bool} {a b : Fin d.length} (hab : a ≤ b) (hgap : d.IntervalParameter a b r)
    (w : Fin d.length → Fin d.length → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hsupp : ∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ b)
    (hp : 0 < w a a) :
    ∃ P' : ℝ[X], 0 < (f (σ (weightedProduct C d r w P') v)).re := by
  letI := Module.compHom Y (algebraMap ℝ ℂ)
  letI : IsScalarTower ℝ ℂ Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : SMulCommClass ℂ ℝ Y :=
    ⟨fun z c y ↦ smul_comm z ((algebraMap ℝ ℂ) c) y⟩
  obtain ⟨P',hP⟩ := h.positive hd hu H he hv hz hab hgap w hw hsupp hp
  refine ⟨P',?_⟩
  simp only [weightedProduct,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  simpa only [Q.contraction_original ρ hd] using hP

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
