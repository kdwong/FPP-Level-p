import AlgebraicFPP.Symplectic.SeparatingFactor

/-! Separation of an individual vector using a product decomposition. -/


noncomputable section

open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.Representations

attribute [local instance 100] LieRing.ofAssociativeRing
variable {B g a V : Type*} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [LieRing a] [LieAlgebra ℂ a] {P : GKCoordinates B g} [P.Presentation]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
  [AddCommGroup V] [Module ℂ V]
  (Z : Representations P) (i : a →ₗ⁅ℂ⁆ g) (π : a →ₗ⁅ℂ⁆ Module.End ℂ V)


theorem product_maps_separate {b : Type*} [LieRing b] [LieAlgebra ℂ b]
    (hp : RationalComodule.AlgebraicPointsSeparate B) (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hi : Z.IsIrreducible)
    (E : (a × b) ≃ₗ⁅ℂ⁆ g) (he : ∀ x, i x = E (x,0))
    (f : Z.V →ₗ[ℂ] V) (hf : f ≠ 0)
    (hL : ∀ x w, f (Z.action (i x) w) = π x (f w)) (v : Z.V) (hv : v ≠ 0) :
    ∃ t : Z.V →ₗ[ℂ] V, t v ≠ 0 ∧ ∀ x w, t (Z.action (i x) w) = π x (t w) := by
  let p := (LieHom.fst ℂ a b).comp E.symm.toLieHom
  refine Z.factor_maps_separate i π hp hc hi p ?_ ?_ f hf hL v hv
  · intro x
    change (E.symm (i x)).1 = x
    rw [he,E.symm_apply_apply]
  intro x y hy
  change (E.symm y).1 = 0 at hy
  apply (show Function.Injective E.symm from E.symm.injective)
  rw [he,E.symm.map_lie,E.symm_apply_apply,map_zero]
  change (⁅x,(E.symm y).1⁆,⁅(0 : b),(E.symm y).2⁆) = (0,0)
  rw [hy,lie_zero,zero_lie]

end ClassicalFPP.Representations
