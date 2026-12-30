import AlgebraicFPP.UnitaryTwoRowLie
import AlgebraicFPP.UnitaryFactorsDifferential
import SharedGK.Modules.Structure

/-! The two commuting actions on an ambient representation. -/
noncomputable section
open CategoryTheory LieAlgebra LieModule Langlands.RealCoveringGroups TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4150
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates
open RationalComodule Representations UnitarySection UnitaryPieri
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} (C : UnitaryMatrixCoordinates F)
local notation "B₀" => ℂ ⊗[ℝ] A
local notation "k" => AlgebraicGroupLieAlgebra ℂ (B₀)
local notation "M[" r "]" => Matrix (Fin r) (Fin r) ℂ
local notation:max "Vᶜ" τ:arg => (Fin (τ).dim → ℂ)

/-- The two compact matrix actions on the given ambient module. -/
abbrev topAction (X : Representations.{0} P) : (M[p]) →ₗ⁅ℂ⁆ Module.End ℂ X.V :=
  X.action.comp (C.lie.symm.toLieHom.comp (leftBlock p q))

abbrev bottomAction (X : Representations.{0} P) : (M[q]) →ₗ⁅ℂ⁆ Module.End ℂ X.V :=
  X.action.comp (C.lie.symm.toLieHom.comp (rightBlock p q))

theorem rows_commute (X : Representations.{0} P) (u : M[p]) (v : M[q]) :
    Commute (C.topAction X u) (C.bottomAction X v) := by
  have h := (X.action.comp C.lie.symm.toLieHom).map_lie (leftBlock p q u) (rightBlock p q v)
  rw [blocks_commute,map_zero] at h
  have he : ⁅C.topAction X u,C.bottomAction X v⁆ = 0 := h.symm
  rw [Ring.lie_def,sub_eq_zero] at he
  exact he

theorem rows_action_sum (X : Representations.{0} P) (D : k) :
    C.topAction X (topVelocity C.compact D) + C.bottomAction X (bottomVelocity C.compact D) =
      X.action (P.inclusion D) := by
  change X.action (C.lie.symm (leftBlock p q (topVelocity C.compact D))) +
    X.action (C.lie.symm (rightBlock p q (bottomVelocity C.compact D))) = _
  rw [← map_add,← map_add,blocks_add]
  have h : unitaryBlockDiagonal (topVelocity C.compact D) (bottomVelocity C.compact D) =
      C.lie (P.inclusion D) := (C.inclusion D).symm
  rw [h,C.lie.symm_apply_apply]

end UnitaryMatrixCoordinates

end ClassicalFPP
