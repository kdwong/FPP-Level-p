import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisComplex
import AlgebraicFPP.UnitaryBlockHeight

/-! The grade of an arbitrary polynomial entry of the ambient matrix. -/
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

theorem axis_height (H : g) (he : C.lie H = heightMatrix d) (i j : J) :
    ⁅H,Q.axisUnit i j⁆ =
      (((i.1.val : ℝ) - j.1.val : ℝ) : ℂ) • Q.axisUnit i j := by
  apply C.lie.injective
  change C.lie ⁅H,Q.axisUnit i j⁆ = C.lie ((((i.1.val : ℝ) - j.1.val : ℝ) : ℂ) • Q.axisUnit i j)
  rw [C.lie.map_lie,he,map_smul,heightMatrix,Ring.lie_def]
  refine Matrix.ext fun a b ↦ ?_
  rw [Matrix.sub_apply,Matrix.smul_apply,diagonal_mul,mul_diagonal,smul_eq_mul]
  by_cases e : C.lie (Q.axisUnit i j) a b = 0
  · rw [e,mul_zero,zero_mul,sub_zero,mul_zero]
  obtain ⟨ha,hb⟩ := Q.axis_support i j a b e
  rw [blockHeight,blockHeight,ha,hb,Complex.ofReal_sub,sub_mul]
  ring

theorem axis_graded (H : g) (he : C.lie H = heightMatrix d) :
    Graded (ρ H) (fun i : J ↦ (i.1.val : ℝ)) E₁ := by
  apply Graded.add _ (graded_scalar _ _ _)
  intro i j
  have h := ρ.map_lie H (Q.axisUnit i j)
  rw [Q.axis_height H he,map_smul,Ring.lie_def,
    show ∀ c : ℝ, (c : ℂ) • ρ (Q.axisUnit i j) = c • ρ (Q.axisUnit i j) from
      fun c ↦ IsScalarTower.algebraMap_smul ℂ c _] at h
  exact h.symm

theorem axis_polynomial_grade (H : g) (he : C.lie H = heightMatrix d)
    {s : ℂ} (hv : ρ H v = s • v) (P' : ℝ[X]) (i j : J) :
    ρ H (aeval (Q.shiftedAction ρ) P' i j v) =
      (s + (((i.1.val : ℝ) - j.1.val : ℝ) : ℂ)) • aeval (Q.shiftedAction ρ) P' i j v := by
  rw [Q.real_shifted ρ,aeval_map,Matrix.map_apply]
  let A := aeval E₁ P' i j
  change ρ H (A v) = _ • A v
  have h : ρ H * A - A * ρ H = ((i.1.val : ℝ) - j.1.val) • A :=
    (Q.axis_graded ρ H he).polynomial P' i j
  have h' := congrArg (fun a : EndY ↦ a v) h
  simp only [LinearMap.sub_apply,Module.End.mul_apply,hv,map_smul,LinearMap.smul_apply] at h'
  rw [add_smul,show ∀ c : ℝ, (c : ℂ) • A v = c • A v from
    fun c ↦ IsScalarTower.algebraMap_smul ℂ c _]
  exact sub_eq_iff_eq_add'.mp h'

theorem axis_lower_vanishes (H : g) (he : C.lie H = heightMatrix d)
    {s : ℂ} (hv : ρ H v = s • v)
    (hz : ∀ t : ℂ, t.re < s.re → ∀ y : Y, ρ H y = t • y → y = 0)
    (P' : ℝ[X]) (i j : J) (hij : i.1 < j.1) :
    aeval (Q.shiftedAction ρ) P' i j v = 0 := by
  apply hz _ _ _ (Q.axis_polynomial_grade ρ v H he hv P' i j)
  rw [Complex.add_re,Complex.ofReal_re]
  have e : (i.1.val : ℝ) < j.1.val := by exact_mod_cast (show i.1.val < j.1.val from hij)
  linarith

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
