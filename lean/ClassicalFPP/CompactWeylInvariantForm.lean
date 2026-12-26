import ClassicalFPP.FiniteInvariantWeightForm
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! A positive real form on compact weights invariant under the Weyl group. -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra

namespace ClassicalFPP

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [IsKilling ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra]

private abbrev compactRootPairing := IsKilling.rootSystem H

/-- The real-linear action of the Weyl group on compact weights. -/
def compactWeylRealAction (w : (compactRootPairing H).weylGroup) :
    Module.Dual ℂ H ≃ₗ[ℝ] Module.Dual ℂ H :=
  (RootPairing.Equiv.weightEquiv (compactRootPairing H)
    (compactRootPairing H) w.1).restrictScalars ℝ

theorem compactWeylRealAction_mul (g h : (compactRootPairing H).weylGroup)
    (x : Module.Dual ℂ H) :
    compactWeylRealAction H g (compactWeylRealAction H h x) =
      compactWeylRealAction H (g * h) x := by
  change g • (h • x) = (g * h) • x
  exact (smul_smul g h x).symm

/-- A positive Weyl-invariant real bilinear form on compact weights. -/
def compactWeylInvariantForm : LinearMap.BilinForm ℝ (Module.Dual ℂ H) := by
  letI : Finite (compactRootPairing H).weylGroup :=
    RootPairing.finite_weylGroup (compactRootPairing H)
  letI : Fintype (compactRootPairing H).weylGroup := Fintype.ofFinite _
  exact finiteInvariantForm (compactWeylRealAction H) finiteRealCoordinateForm

theorem compactWeylInvariantForm_symmetric :
    (compactWeylInvariantForm H).IsSymm := by
  letI : Finite (compactRootPairing H).weylGroup :=
    RootPairing.finite_weylGroup (compactRootPairing H)
  letI : Fintype (compactRootPairing H).weylGroup := Fintype.ofFinite _
  exact finiteInvariantForm_symmetric (compactWeylRealAction H)
    finiteRealCoordinateForm finiteRealCoordinateForm_symmetric

theorem compactWeylInvariantForm_positive (x : Module.Dual ℂ H) (hx : x ≠ 0) :
    0 < compactWeylInvariantForm H x x := by
  letI : Finite (compactRootPairing H).weylGroup :=
    RootPairing.finite_weylGroup (compactRootPairing H)
  letI : Fintype (compactRootPairing H).weylGroup := Fintype.ofFinite _
  exact finiteInvariantForm_positive (compactWeylRealAction H)
    finiteRealCoordinateForm finiteRealCoordinateForm_positive x hx

theorem compactWeylInvariantForm_reflection (γ : H.root)
    (x y : Module.Dual ℂ H) :
    compactWeylInvariantForm H
      ((compactRootPairing H).reflection γ x)
      ((compactRootPairing H).reflection γ y) =
        compactWeylInvariantForm H x y := by
  letI : Finite (compactRootPairing H).weylGroup :=
    RootPairing.finite_weylGroup (compactRootPairing H)
  letI : Fintype (compactRootPairing H).weylGroup := Fintype.ofFinite _
  have he (z : Module.Dual ℂ H) :
      (compactRootPairing H).reflection γ z =
        compactWeylRealAction H (RootPairing.weylGroup.ofIdx (compactRootPairing H) γ) z := by
    change (compactRootPairing H).reflection γ z =
      (RootPairing.weylGroup.ofIdx (compactRootPairing H) γ) • z
    rw [RootPairing.weylGroup.ofIdx_smul]
    rw [← RootPairing.Equiv.reflection_weightEquiv]
    rfl
  rw [he x, he y]
  exact finiteInvariantForm_invariant (compactWeylRealAction H)
    (compactWeylRealAction_mul H) finiteRealCoordinateForm
    (RootPairing.weylGroup.ofIdx (compactRootPairing H) γ) x y

/-- Invariance under the usual reflection formula in a root and its
canonical coroot. -/
theorem compactWeylInvariantForm_reflection_formula (γ : H.root)
    (x y : Module.Dual ℂ H) :
    compactWeylInvariantForm H
      (x - x (IsKilling.coroot γ.1) • γ.1.toLinear)
      (y - y (IsKilling.coroot γ.1) • γ.1.toLinear) =
        compactWeylInvariantForm H x y := by
  have hx : x - x (IsKilling.coroot γ.1) • γ.1.toLinear =
      (compactRootPairing H).reflection γ x := by
    rw [RootPairing.reflection_apply]
    rfl
  have hy : y - y (IsKilling.coroot γ.1) • γ.1.toLinear =
      (compactRootPairing H).reflection γ y := by
    rw [RootPairing.reflection_apply]
    rfl
  rw [hx, hy]
  exact compactWeylInvariantForm_reflection H γ x y

end ClassicalFPP
