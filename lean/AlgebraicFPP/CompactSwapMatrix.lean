import SharedGK.Modules.Basic
import AlgebraicFPP.RealPlaneReflection

noncomputable section
open LieAlgebra Matrix
set_option autoImplicit false
set_option maxHeartbeats 470000
namespace ClassicalFPP.SectionNine
attribute [local instance 100] LieRing.ofAssociativeRing
variable {I L : Type} [Fintype I] [DecidableEq I] [LieRing L] [LieAlgebra ℂ L]

/-- Conjugation by a permutation of a basis permutes
both indices of every matrix in that basis. -/
theorem compact_swap_matrix (p : Equiv.Perm I)
    (X Y : Matrix I I ℂ)
    (h : ∀ (v : I → ℂ) (i : I),
      Y.toLin' (fun j ↦ v (p j)) i = X.toLin' v (p i)) :
    Y = Matrix.reindexLieEquiv p.symm X := by
  ext i j
  have he := h (fun k ↦ if p j = k then 1 else 0) i
  change Y i j = X (p i) (p j)
  simpa only [Matrix.toLin'_apply, mulVec, dotProduct, p.injective.eq_iff, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] using he

/-- If a faithful matrix Lie algebra is stable under an involutive
permutation of the coordinates, that permutation induces a Lie
automorphism of the original algebra. -/
def compact_swap_equiv (p : Equiv.Perm I) (hp : Function.Involutive p)
    (f : L →ₗ⁅ℂ⁆ Matrix I I ℂ) (hf : Function.Injective f)
    (s : L → L) (h : ∀ X, f (s X) = Matrix.reindexLieEquiv p.symm (f X)) :
    L ≃ₗ⁅ℂ⁆ L := by
  have hi : Function.Involutive s := by
    intro X
    apply hf
    rw [h,h]
    ext i j
    change f X (p (p i)) (p (p j)) = f X i j
    rw [hp i,hp j]
  exact
    { toFun := s
      invFun := s
      left_inv := hi
      right_inv := hi
      map_add' := fun X Y ↦ hf (by rw [h, map_add, map_add, map_add, h, h])
      map_smul' := fun a X ↦ hf (by rw [h, map_smul, map_smul, RingHom.id_apply, map_smul, h])
      map_lie' := by
        intro X Y
        apply hf
        rw [h, f.map_lie, LieEquiv.map_lie, f.map_lie, h, h] }

end ClassicalFPP.SectionNine
