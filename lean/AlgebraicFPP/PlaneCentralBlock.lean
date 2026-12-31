import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneBlockProjector
import AlgebraicFPP.PlaneDirectFactor
import AlgebraicFPP.PlaneCommonLevi

/-! The general linear projection of a centralizing action and its complementary summand. -/
noncomputable section
open Module Matrix LieAlgebra
open scoped Classical Matrix
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open Langlands.RealCoveringGroups OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]
    {Q : Matrix J J ℂ}

namespace HyperbolicFrame
variable (F : HyperbolicFrame Q ι)

variable {y : Type} [LieRing y] [LieAlgebra ℂ y]
  (L : y →ₗ⁅ℂ⁆ Matrix J J ℂ) (D : Matrix ι ι ℂ)
  (hl : Function.Injective L)
  (hL : ∀ X, (∃ Z, L Z = X) ↔ X ∈ skewAdjointMatricesLieSubalgebra Q ∧ ⁅F.gl D,X⁆ = 0)
  (hu : ∀ X, ⁅F.gl 1,L X⁆ = 0)

include hL in
theorem inRange (X : SRV.elementCentralizer D) : ∃ Z, L Z = F.gl X.val := by
  refine (hL _).mpr ⟨F.member _,?_⟩
  rw [←F.gl.map_lie,show ⁅D,X.val⁆ = 0 from X.property,map_zero]

local notation "d" => F.projection L hu
include hL hu in
theorem restricted_mem (X : y) : (d) X ∈ SRV.elementCentralizer D := by
  obtain ⟨hs,h⟩ := (hL (L X)).mp ⟨X,rfl⟩
  change ⁅D,(d) X⁆ = 0
  apply F.inj
  rw [← F.lift_bracket L hu (fun Y ↦ ((hL _).mp ⟨Y,rfl⟩).1),h,map_zero]

def restrictBlock : y →ₗ⁅ℂ⁆ SRV.elementCentralizer D where
  toLinearMap := (d).toLinearMap.codRestrict (SRV.elementCentralizer D).toSubmodule
    (F.restricted_mem L D hL hu)
  map_lie' := fun {X Y} ↦ Subtype.ext ((d).map_lie X Y)

local notation "t" => F.inRange L D hL
def liftBlock : SRV.elementCentralizer D →ₗ⁅ℂ⁆ y where
  toFun X := ((t) X).choose
  map_add' X Y := hl (by rw [map_add,((t) _).choose_spec,((t) _).choose_spec,((t) _).choose_spec]; exact map_add F.gl _ _)
  map_smul' c X := hl (by rw [map_smul,((t) _).choose_spec,((t) _).choose_spec]; exact map_smul F.gl _ _)
  map_lie' {X Y} := hl (by rw [L.map_lie,((t) _).choose_spec,((t) _).choose_spec,((t) _).choose_spec]; exact F.gl.map_lie _ _)

theorem liftBlock_val (X : SRV.elementCentralizer D) :
    L (F.liftBlock L D hl hL X) = F.gl X.val := ((t) X).choose_spec

def summand : DirectFactor y (SRV.elementCentralizer D) where
  fst := F.restrictBlock L D hL hu
  embed := F.liftBlock L D hl hL
  project X := Subtype.ext (by
    change F.restrict (L (F.liftBlock L D hl hL X)) = X.val
    rw [F.liftBlock_val,F.restrict_gl])
  bracket X Y := hl (by
    rw [L.map_lie,F.liftBlock_val,F.liftBlock_val]
    exact F.lift_bracket L hu (fun Z ↦ ((hL _).mp ⟨Z,rfl⟩).1) Y X.val)

#print axioms summand
end HyperbolicFrame
end ClassicalFPP.OrdinaryGrading
