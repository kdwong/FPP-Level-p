import AlgebraicFPP.UnitaryAxisPositive
import AlgebraicFPP.UnitaryPrincipalEigenMultiplicity
import AlgebraicFPP.UnitaryAngularFunctional

/-! Evaluation at the identity on the lowest grading eigenspace. -/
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

variable (Z : Representations.{0} Q.leviPair) (ε : Y →ₗ[ℂ] Z.V)

/-- The counit intertwines the Levi action up to the exterior twist.
It is injective on the initial eigenspace of the compact grading element. -/
structure AngularCounit (H : g) (s : ℂ) : Prop where
  equivariant : ∀ (x : Q.levi) y,
    ε (ρ x.val y) = Z.action x (ε y) + Q.axisTwist x • ε y
  detects : ∀ y : Y, ρ H y = s • y → ε y = 0 → y = 0

namespace AngularCounit

variable {Q ρ Z ε} {H : g} {s : ℂ} (h : Q.AngularCounit ρ Z ε H s)
include h

theorem initial (he : C.lie H = heightMatrix d)
    (hv : ρ H v = s • v) (ha : Q.AngularVector (fun _ ↦ false) Z.action (ε v)) :
    Q.AngularEigen ρ v := by
  intro x hx
  let c := d.angularTrace 0 (C.lie x.val) + Q.axisTwist x
  apply sub_eq_zero.mp
  apply h.detects
  · let z : Q.levi := ⟨H,Q.height_levi H he⟩
    have hcomm : ρ H * ρ x.val = ρ x.val * ρ H := by
      have e : ⁅H,x.val⁆ = 0 := congrArg Subtype.val (Q.height_central z he x)
      have e' := ρ.map_lie H x.val
      rw [e,map_zero,Ring.lie_def] at e'
      exact sub_eq_zero.mp e'.symm
    change ρ H (ρ x.val v - c • v) = _
    rw [map_sub,map_smul,← Module.End.mul_apply,hcomm,Module.End.mul_apply,hv,
      map_smul,smul_sub,smul_comm c s]
  rw [map_sub,h.equivariant,map_smul,ha x hx,add_smul,orient_none,sub_self]

theorem of_normalized (hZ : Q.IsPrincipalSeries Z) (hd : d.IsValid)
    (hv : ε v ≠ 0) (ha : Q.AngularVector (fun _ ↦ false) Z.action (ε v))
    (hv' : Q.AngularEigen ρ v) :
    ∃ f : Y →ₗ[ℂ] ℂ, Q.AxisEvaluation ρ v f := by
  obtain ⟨t,ht,_,hn⟩ := Q.principal_angular_evaluation Z hZ
  have hne : t (ε v) ≠ 0 := hn (fun _ ↦ false) hd _ hv ha
  refine ⟨(t (ε v))⁻¹ • (t.comp ε),?_,hv',?_⟩
  · change (t (ε v))⁻¹ * t (ε v) = 1
    exact inv_mul_cancel₀ hne
  intro x y hy w
  simp only [LinearMap.smul_apply,LinearMap.comp_apply,h.equivariant,map_add,
    ht x y hy.symm,map_smul,smul_eq_mul]
  ring

end AngularCounit

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
