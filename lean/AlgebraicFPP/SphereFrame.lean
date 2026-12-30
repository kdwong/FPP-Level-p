import AlgebraicFPP.SphereActions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NoncommRing

/-! The infinitesimal rotations and boosts of an orthogonal rank one factor. -/

noncomputable section
open Module
open scoped Classical

namespace ClassicalFPP.OrdinaryInduction.Angular.Sphere

set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3200

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι g l V : Type} [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup V] [Module ℂ V]

/-- The infinitesimal compact rotations and the vector representation
on boosts. The index none designates the distinguished axis. -/
structure OrthogonalFrame (ι g : Type) [LieRing g] where
  J : Option ι → Option ι → g
  X : Option ι → g
  diagonal : ∀ i, J i i = 0
  skew : ∀ i j, J i j = -J j i
  rotates : ∀ i j k, ⁅J i j,X k⁆ =
    (if i = k then X j else 0) - (if j = k then X i else 0)
  bracket : ∀ i j k m, ⁅J i j,J k m⁆ =
    ((if i = k then J j m else 0) - (if j = k then J i m else 0)) +
    ((if i = m then J k j else 0) - (if j = m then J k i else 0))

namespace OrthogonalFrame

def map (F : OrthogonalFrame ι g) (π : g →ₗ⁅ℂ⁆ l) : OrthogonalFrame ι l where
  J i j := π (F.J i j)
  X i := π (F.X i)
  diagonal i := by rw [F.diagonal, map_zero]
  skew i j := by rw [F.skew i j,map_neg]
  rotates i j k := by rw [← LieHom.map_lie, F.rotates]; simp only [map_sub,apply_ite π,map_zero]
  bracket i j k m := by
    rw [← LieHom.map_lie, F.bracket]
    simp only [map_add,map_sub,apply_ite π,map_zero]

variable (F : OrthogonalFrame ι (End ℂ V))

def actions : PlaneActions ι V where
  H := F.X none
  Y i := F.X (some i)
  A i := F.J none (some i)
  M i j := F.J (some i) (some j)

theorem actions_bracket (i j : ι) (x : V) :
    F.actions.A i (F.actions.A j x) - F.actions.A j (F.actions.A i x) = F.actions.M i j x := by
  have h : ⁅F.J none (some i),F.J none (some j)⁆ = F.J (some i) (some j) := by
    rw [F.bracket]
    simp [F.diagonal]
  exact LinearMap.congr_fun h x

variable [Fintype ι]

def casimir : End ℂ V := -(1/2 : ℂ) • ∑ i, ∑ j, F.J i j * F.J i j

theorem casimir_eq : F.casimir = F.actions.omega := by
  have hs (i : ι) : F.J (some i) none * F.J (some i) none =
      F.J none (some i) * F.J none (some i) := by rw [F.skew _ none, neg_mul_neg]
  unfold casimir
  rw [Fintype.sum_option]
  simp_rw [Fintype.sum_option, hs]
  rw [F.diagonal none,zero_mul,zero_add,Finset.sum_add_distrib]
  change _ = -(∑ i, F.J none (some i) * F.J none (some i)) -
    (1/2 : ℂ) • ∑ i, ∑ j, F.J (some i) (some j) * F.J (some i) (some j)
  module

end OrthogonalFrame
end ClassicalFPP.OrdinaryInduction.Angular.Sphere
