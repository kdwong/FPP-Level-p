import AlgebraicFPP.DeterminantAtIdentity
import ClassicalFPP.GroupLikePointCharacter

/-! Determinants of the invariant coordinate spaces of a rational matrix representation. -/
noncomputable section
open Matrix WithConv HopfAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency false
namespace ClassicalFPP
namespace RationalComodule
variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B] {ι : Type*}

variable [Fintype ι] [DecidableEq ι]
  (U : Matrix ι ι B)
  (hu : U.map (Bialgebra.counitAlgHom ℂ B) = 1)
  (hm : ∀ x y : WithConv (B →ₐ[ℂ] ℂ),
    U.map (x*y).ofConv = U.map x.ofConv * U.map y.ofConv)
  (m : ι → ℤ) (hs : ∀ i j, m i ≠ m j → U i j = 0)

/-- The determinant on a level set of the weight function. -/
def weightMatrix (a : ℤ) : Matrix {i // m i = a} {i // m i = a} B :=
  U.submatrix Subtype.val Subtype.val

include hu in
theorem weightMatrix_one (a : ℤ) :
    (weightMatrix U m a).map (Bialgebra.counitAlgHom ℂ B) = 1 := by
  ext i j
  change U.map (Bialgebra.counitAlgHom ℂ B) i.val j.val = _
  rw [hu]
  simp only [Matrix.one_apply,Subtype.val_inj]

include hm hs in
theorem weightMatrix_mul (a : ℤ) (x y : WithConv (B →ₐ[ℂ] ℂ)) :
    (weightMatrix U m a).map (x*y).ofConv =
      (weightMatrix U m a).map x.ofConv * (weightMatrix U m a).map y.ofConv := by
  ext i j
  change U.map (x*y).ofConv i.val j.val = _
  rw [hm,Matrix.mul_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective (fun r : {i // m i = a} ↦ r.val)
    Subtype.val_injective _ _ ?_ (fun _ ↦ rfl)
  intro l hl
  have h : m i.val ≠ m l := fun e ↦ hl ⟨⟨l,e.symm.trans i.property⟩,rfl⟩
  rw [Matrix.map_apply,hs _ _ h,map_zero,zero_mul]

def weightDeterminant (u : U.map (Bialgebra.counitAlgHom ℂ B) = 1)
    (mul : ∀ x y : WithConv (B →ₐ[ℂ] ℂ),
      U.map (x*y).ofConv = U.map x.ofConv * U.map y.ofConv)
    (supp : ∀ i j, m i ≠ m j → U i j = 0) (hB : AlgebraicPointsSeparate B) (a : ℤ) : GroupLike ℂ B := by
  refine ⟨(weightMatrix U m a).det, groupLike_of_point_character hB _ ?_ ?_⟩
  · change Bialgebra.counitAlgHom ℂ B (weightMatrix U m a).det = 1
    rw [AlgHom.map_det,AlgHom.mapMatrix_apply,weightMatrix_one U u m a,det_one]
  · intro x y
    simp only [AlgHom.map_det,AlgHom.mapMatrix_apply,weightMatrix_mul U mul m supp,det_mul]

end RationalComodule

end ClassicalFPP
