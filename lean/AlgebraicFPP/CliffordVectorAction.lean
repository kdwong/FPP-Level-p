import AlgebraicFPP.CliffordRowSigns
import ClassicalFPP.SectionSevenContraction

/-! Clifford multiplication on the spinor carried by the larger row.
Coordinates are Euclidean, so multiplication by a unit vector has
inverse multiplication by its negative. -/

noncomputable section
open scoped Classical TensorProduct
open Module
set_option autoImplicit false
set_option maxHeartbeats 540000

namespace ClassicalFPP.SectionSeven

variable {c d : ℕ} {X Y W : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

open SpinClifford Representation

namespace Axes
variable {I : Type} [Fintype I] [LinearOrder I]
    (F : CliffordAlgebra (form I) →ₐ[ℂ] End ℂ X) (ε : ℂ)

theorem spinRow_mul (v : I → ℂ) {x : X} (hx : x ∈ spinRow F ε) :
    multiplication F v x ∈ spinRow F (-ε) := by
  by_cases he : Even (Fintype.card I)
  · rw [spinRow, if_pos he] at hx ⊢
    exact multiplication_mem_chirality F he ε v hx
  simp [spinRow, he]

def spinMul : (I → ℂ) →ₗ[ℂ] spinRow F ε →ₗ[ℂ] spinRow F (-ε) where
  toFun v := ((multiplication F v).comp (spinRow F ε).subtype).codRestrict _
    (fun x ↦ spinRow_mul F ε v x.property)
  map_add' u v := LinearMap.ext fun x ↦ Subtype.ext (by
    change multiplication F (u + v) x.val = multiplication F u x.val + multiplication F v x.val
    rw [map_add, LinearMap.add_apply])
  map_smul' z v := LinearMap.ext fun x ↦ Subtype.ext (by
    change multiplication F (z • v) x.val = z • multiplication F v x.val
    rw [map_smul, LinearMap.smul_apply])

def spinAxisEquiv (i : I) : spinRow F ε ≃ₗ[ℂ] spinRow F (-ε) where
  toLinearMap := spinMul F ε (Pi.basisFun ℂ I i)
  invFun y := ⟨-(coordinate F i y.val), (spinRow F ε).neg_mem (by
    simpa only [neg_neg] using spinRow_mul F (-ε) (Pi.basisFun ℂ I i) y.property)⟩
  left_inv x := by
    apply Subtype.ext
    change -(coordinate F i (coordinate F i x.val)) = x.val
    rw [coordinate_square_apply, neg_neg]
  right_inv y := by
    apply Subtype.ext
    change coordinate F i (-(coordinate F i y.val)) = y.val
    rw [map_neg, coordinate_square_apply, neg_neg]

variable {H : Type} [Group H]
    (E : Representation ℂ H (I → ℂ))
    (S : Representation ℂ H (spinRow F ε)) (T : Representation ℂ H (spinRow F (-ε)))

def spinIntertwiner
    (h : ∀ g v x, multiplication F (E g v) (S g x).val =
        (T g (spinMul F ε v x)).val) :
    (E.tprod S).IntertwiningMap T :=
  (TensorProduct.lift (spinMul F ε)).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro g w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v x =>
      change TensorProduct.lift (spinMul F ε) (E g v ⊗ₜ[ℂ] S g x) =
        T g (spinMul F ε v x)
      exact Subtype.ext (h g v x))

end Axes
end ClassicalFPP.SectionSeven
