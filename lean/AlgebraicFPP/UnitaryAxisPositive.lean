import SharedGK.Modules.Basic
import AlgebraicFPP.UnitaryAxisGrade

/-! Strict positivity of the weighted trace on the selected angular line. -/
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

def AngularEigen (x : Y) : Prop :=
  ∀ z : Q.levi, (∃ T, Q.leviPair.inclusion T = z) →
    ρ z.val x = (d.angularTrace 0 (C.lie z.val) + Q.axisTwist z) • x

theorem AngularEigen.trace {Q : C.BlockInductionCoordinates d B D} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ Y}
    {v : Y} (h : Q.AngularEigen ρ v) (hd : d.IsValid)
    (r : Bool) (k : Fin d.length) (s : Bool) (P' : ℝ[X]) :
    Q.AngularEigen ρ (principalTrace (Q.shiftedAction ρ)
      ((d.axisDecomposition r).rowSet k s) P' v) := by
  rw [Q.real_shifted ρ,trace_real]
  intro z hz
  have he := Q.trace_compact ρ hd z hz r k s P'
  let b := principalTrace (Q.complexShift ρ) ((d.axisDecomposition r).rowSet k s) P'
  change ρ z.val * b = b * ρ z.val at he
  change ρ z.val (b v) = _ • b v
  rw [← Module.End.mul_apply,he,Module.End.mul_apply,h z hz,map_smul]

namespace AxisEvaluation
variable {Q ρ v f} (h : Q.AxisEvaluation ρ v f)
include h

theorem positive (hd : d.IsValid)
    (hu : ∀ x, Q.AngularEigen ρ x → ∃ c : ℂ, x = c • v)
    (H : g) (he : C.lie H = heightMatrix d)
    {s : ℂ} (hv : ρ H v = s • v)
    (hz : ∀ t : ℂ, t.re < s.re → ∀ y : Y, ρ H y = t • y → y = 0)
    {r : Bool} {a b : Fin d.length} (hab : a ≤ b) (hgap : d.IntervalParameter a b r)
    (w : Fin d.length → Fin d.length → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hsupp : ∀ i j, w i j ≠ 0 → a ≤ i ∧ j ≤ b)
    (hp : 0 < w a a) :
    ∃ P' : ℝ[X], 0 < ∑ i, ∑ j, w i j *
      (f (contraction (Q.complexShift ρ) ((d.axisDecomposition r).rowSet i false)
        ((d.axisDecomposition r).rowSet j true) P' P' v)).re := by
  let t := Complex.reLm.comp (f.restrictScalars ℝ)
  let u := (Complex.reLm + Complex.imLm).comp (f.restrictScalars ℝ)
  have ht : t v = 1 := by change (f v).re = 1; rw [h.normalize,Complex.one_re]
  have h₁ : d.HasBlockEvaluation r (d.axisDecomposition r) (Q.shiftedAction ρ) v t :=
    (h.laws hd Complex.reLm Complex.one_re).block_evaluation Q.order r hd
  have h₂ : d.HasBlockEvaluation r (d.axisDecomposition r) (Q.shiftedAction ρ) v u :=
    (h.laws hd (Complex.reLm + Complex.imLm)
      (by change (1 : ℂ).re + (1 : ℂ).im = 1; simp)).block_evaluation Q.order r hd
  have hline (x : Y) (hx : Q.AngularEigen ρ x) (e : t x = u x) : x = t x • v := by
    obtain ⟨c,rfl⟩ := hu x hx
    change (f (c • v)).re = (f (c • v)).re + (f (c • v)).im at e
    change c • v = (f (c • v)).re • v
    rw [map_smul,h.normalize,smul_eq_mul,mul_one] at e ⊢
    have hc : c = (c.re : ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
    exact (congrArg (fun z : ℂ ↦ z • v) hc).trans (IsScalarTower.algebraMap_smul ℂ c.re v)
  have ha : Q.AngularEigen ρ v := h.compact
  obtain ⟨P',hP⟩ := hgap.positive hab (Q.shifted_covariant ρ hd) ht
    (Q.axis_lower_vanishes ρ v H he hv hz)
    (fun k l p ↦ hline _ (ha.trace hd r k l p)) h₁ h₂ w hw hsupp hp
  simp only [Decomposition.weighted,Q.real_shifted ρ,contraction_real] at hP
  exact ⟨P',hP⟩

end AxisEvaluation

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
