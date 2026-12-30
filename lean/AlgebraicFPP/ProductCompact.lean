import AlgebraicFPP.JointNormalization
import ClassicalFPP.ProductCompactPoints

/-! Compact real points for a direct product. -/
noncomputable section
open WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule

variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (K : CompactRealization A) (L : CompactRealization B)

theorem complexPoints_injective (U : Type) [CommRing U] [HopfAlgebra ℝ U] :
    Function.Injective (complexPointHom U) := by
  intro p q h
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  apply Complex.ofReal_injective
  have he := congrArg (fun f : Points (ℂ ⊗[ℝ] U) ↦ f.ofConv ((1 : ℂ) ⊗ₜ[ℝ] a)) h
  simpa only [complexPointHom_apply,complexPoint_tmul,one_mul] using he

local notation "U" => A ⊗[ℝ] B
local notation "η" => productPointHom A B K.complexPoints L.complexPoints

/-- The product point evaluates a pure tensor by multiplying the two values. -/
def productRealPoint (x : K.K × L.K) : WithConv ((U) →ₐ[ℝ] ℝ) :=
  toConv (Algebra.TensorProduct.lift (K.point x.1).ofConv (L.point x.2).ofConv
    (fun _ _ ↦ Commute.all ..))

theorem complex_product (x : K.K × L.K) :
    complexPointHom (U) (K.productRealPoint L x) = (η) x := by
  apply WithConv.ext
  exact (productPointHom_real A B K.complexPoints L.complexPoints
    (fun k ↦ (K.point k).ofConv) (fun l ↦ (L.point l).ofConv)
    (fun _ ↦ rfl) (fun _ ↦ rfl) x.1 x.2).symm

def productRealHom : K.K × L.K →* WithConv ((U) →ₐ[ℝ] ℝ) where
  toFun := K.productRealPoint L
  map_one' := by
    apply complexPoints_injective
    rw [complex_product,map_one,map_one]
  map_mul' x y := by
    apply complexPoints_injective
    rw [complex_product,map_mul,map_mul,complex_product,complex_product]

def product : CompactRealization (U) where
  K := K.K × L.K
  point := K.productRealHom L
  separating := by
    intro a b hab
    refine productPointHom_separating A B K.complexPoints L.complexPoints
      K.separating L.separating a b ?_
    intro x
    change ((η) x).ofConv a = ((η) x).ofConv b
    rw [← complex_product]
    exact hab x
  regular a := by
    apply (continuous_productPointHom A B K.complexPoints L.complexPoints K.regular L.regular a).congr
    intro x
    rw [← complex_product]
    rfl

theorem product_complexPoints (k : K.K) (l : L.K) :
    (K.product L).complexPoints (k,l) = (η) (k,l) :=
  K.complex_product L (k,l)

end ClassicalFPP.ABPTV.CompactRealization
