import SharedGK.Modules.Basic
import AlgebraicFPP.SpinRowLieAction
import Mathlib.Algebra.Lie.TensorProduct

/-! Infinitesimal equivalence of the contragredient tensor action
gives exactly the dual plane identities on the original action. -/

noncomputable section
open Module Representation CliffordAlgebra Langlands.RealCoveringGroups
  Langlands.ClassicalAndExceptionalGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven.Axes
open SpinClifford
variable {n c : ℕ}

open LieAlgebra Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (F : CliffordAlgebra (form (Fin n)) →ₐ[ℂ] End ℂ V)
open CompactFactor Langlands.LinearAlgebraicGroups
variable {g W : Type} [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup W] [Module ℂ W]

def tensorAction (ρ : g →ₗ⁅ℂ⁆ End ℂ V) (σ : g →ₗ⁅ℂ⁆ End ℂ W) :
    g →ₗ⁅ℂ⁆ End ℂ (V ⊗[ℂ] W) :=
  letI : LieRingModule g V := LieRingModule.compLieHom V ρ
  letI : LieModule ℂ g V := LieModule.compLieHom V ρ
  letI : LieRingModule g W := LieRingModule.compLieHom W σ
  letI : LieModule ℂ g W := LieModule.compLieHom W σ
  LieModule.toEnd ℂ g (V ⊗[ℂ] W)

theorem tensorAction_apply (ρ : g →ₗ⁅ℂ⁆ End ℂ V) (σ : g →ₗ⁅ℂ⁆ End ℂ W) (x : g)
    (v : V) (w : W) :
    tensorAction ρ σ x (v ⊗ₜ[ℂ] w) = ρ x v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] σ x w := by
  simp [tensorAction, LieModule.toEnd_apply_apply,TensorProduct.LieModule.hasBracketAux] <;> rfl

theorem tensorAction_planes (ρ : g →ₗ⁅ℂ⁆ End ℂ V) (σ : g →ₗ⁅ℂ⁆ End ℂ W)
    {d : SpinPlanes n c → g} {T : SpinPlanes n c → End ℂ V} {S : SpinPlanes n c → End ℂ W}
    (h : ∀ p, ρ (d p) = T p) (k : ∀ p, σ (d p) = S p) (i : SpinPlanes n c) :
    tensorAction ρ σ (d i) = pairGenerator T S i := by
  apply TensorProduct.ext'
  intro v w
  rw [tensorAction_apply,h,k,pairGenerator_tmul]

def oppositeDual (ρ : g →ₗ⁅ℂ⁆ End ℂ V) : g →ₗ⁅ℂ⁆ End ℂ (Dual ℂ V) where
  toFun x := -(ρ x).dualMap
  map_add' x y := by
    rw [map_add]
    ext l v
    simp [LinearMap.dualMap_apply,add_comm]
  map_smul' z x := by
    rw [map_smul]
    ext l v
    simp [LinearMap.dualMap_apply]
  map_lie' {x y} := by
    rw [ρ.map_lie,Ring.lie_def,Ring.lie_def]
    ext l v
    simp [LinearMap.dualMap_apply,End.mul_apply,sub_eq_add_neg,add_comm]

theorem oppositeDual_apply (ρ : g →ₗ⁅ℂ⁆ End ℂ V) (x : g) (l : Dual ℂ V) (v : V) :
    oppositeDual ρ x l v = -(l (ρ x v)) := rfl

variable {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  (D : SpinPlanes n c → AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
  (a : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V)

theorem dualPlaneType_of_equivalence [FiniteDimensional ℂ W] (r : g →ₗ⁅ℂ⁆ End ℂ W)
    {σ : Representation ℂ (spinProduct n c) W} {T : SpinPlanes n c → End ℂ W}
    (ht : PlaneDerivative σ T) {d : SpinPlanes n c → g} (hr : ∀ p, r (d p) = T p)
    (e : V ≃ₗ[ℂ] Dual ℂ W)
    (he : ∀ p v, e (infinitesimal a (D p) v) = oppositeDual r (d p) (e v)) :
    DualPlaneType D a σ := by
  let f := (Module.evalEquiv ℂ W).trans e.dualMap
  refine ⟨f,fun p w ↦ ?_⟩
  have h : (-(infinitesimal a (D p)).dualMap) (f w) = f (T p w) := by
    apply LinearMap.ext
    intro v
    change -(e (infinitesimal a (D p) v) w) = e v (T p w)
    rw [he,oppositeDual_apply,hr,neg_neg]
  rw [h]
  exact (ht p w).linear f.toLinearMap

end ClassicalFPP.SectionSeven.Axes
