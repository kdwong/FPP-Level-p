import AlgebraicFPP.IntegralCircle
import ClassicalFPP.CommutingProductTangent

/-! Commutation of the circles of integral directions. -/
noncomputable section
open Module Langlands.LinearAlgebraicGroups TauCeti.Comodule WithConv
open scoped Classical TensorProduct DirectSum ComplexConjugate Real
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.WeightLattice
open RationalComodule

variable {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  (D : AlgebraicGroupLieAlgebra ℂ A)
local notation "T" => D.val.toLinearMap
local notation "E" => fun a : ℂ ↦ Module.End.maxGenEigenspace D.val.toLinearMap a
local notation "G" => WithConv (A →ₐ[ℂ] ℂ)
variable {ι : Type} [DecidableEq ι] (i : ι) (c : ℂ)
local notation "U" => DiagonalLaurentCoordinate ι
local notation "ε" => (Coalgebra.counit : A →ₗ[ℂ] ℂ)
local notation "H" => WithConv ((U) →ₐ[ℂ] ℂ)
local notation "reg" => (inferInstance : TauCeti.Comodule ℂ A A)
local notation "ρ" => pointRepresentation (reg)
variable (h : IntegralDegrees D c)
local notation "m" a:arg => diagonalLaurentMonomial (degreeRow i c a)

attribute [local instance 100] LieRing.ofAssociativeRing

theorem commutes_with_circle (p : H) (f : A →ₗ[ℂ] A)
    (hf : ∀ x, f ((T) x) = (T) (f x)) (x : A) :
    f ((ρ) (circlePoint D i c h p) x) = (ρ) (circlePoint D i c h p) (f x) := by
  induction x using regular_induction D with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mem a x hx =>
    have hy := map_maxGenEigenspace_of_intertwining (f := T) (g := T) f hf a hx
    rw [circlePoint_regular D i c h p a hx,circlePoint_regular D i c h p a hy,map_smul]

theorem commuting_regular_actions {D' : AlgebraicGroupLieAlgebra ℂ A}
    (hd : ⁅D,D'⁆ = 0) (x : A) :
    D.val.toLinearMap (D'.val.toLinearMap x) = D'.val.toLinearMap (D.val.toLinearMap x) := by
  have hh := (lieAction (B := A) A).map_lie D D'
  rw [hd,map_zero,regular_lieAction_eq_derivation,regular_lieAction_eq_derivation] at hh
  exact sub_eq_zero.mp (LinearMap.congr_fun hh.symm x)

/-- Exponentiating commuting semisimple directions gives commuting
algebraic circles. -/
theorem circles_commute [Fintype ι] (D' : AlgebraicGroupLieAlgebra ℂ A) (j : ι)
    (h' : IntegralDegrees D' c) (hd : ⁅D,D'⁆ = 0) (p q : H) :
    Commute (pointPullback (F := ℂ) (circle D i c h) p)
      (pointPullback (F := ℂ) (circle D' j c h') q) := by
  change circlePoint D i c h p * circlePoint D' j c h' q =
    circlePoint D' j c h' q * circlePoint D i c h p
  apply regular_point_injective
  rw [map_mul,map_mul]
  apply LinearMap.ext
  intro x
  refine commutes_with_circle D' j c h' q ((ρ) (circlePoint D i c h p)) ?_ x
  intro y
  exact (commutes_with_circle D i c h p D'.val.toLinearMap
    (fun z ↦ (commuting_regular_actions D hd z).symm) y).symm

end ClassicalFPP.WeightLattice
