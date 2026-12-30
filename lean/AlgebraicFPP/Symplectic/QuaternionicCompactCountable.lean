import AlgebraicFPP.CompactTopology
import AlgebraicFPP.Symplectic.QuaternionicLevis
import ClassicalFPP.SectionFiveQuaternionicContentLeviFiniteType

/-! Faithful compact realizations and countability for the two quaternionic factors. -/

noncomputable section
open WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open ClassicalFPP.RationalComodule
variable {A B : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  (K : CompactRealization A) (L : CompactRealization B)

theorem product_injective (hk : Function.Injective K.point) (hl : Function.Injective L.point) :
    Function.Injective (K.product L).point := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have he : (K.product L).complexPoints (x,y) = (K.product L).complexPoints (u,v) :=
    congrArg (complexPointHom (A ⊗[ℝ] B)) h
  rw [product_complexPoints,product_complexPoints] at he
  apply Prod.ext
  · apply hk
    apply complexPoints_injective
    change K.complexPoints x = K.complexPoints u
    apply WithConv.ofConv_injective
    rw [← productPointHom_comp_inl A B K.complexPoints L.complexPoints x y,he,
      productPointHom_comp_inl]
  · apply hl
    apply complexPoints_injective
    change L.complexPoints y = L.complexPoints v
    apply WithConv.ofConv_injective
    rw [← productPointHom_comp_inr A B K.complexPoints L.complexPoints x y,he,
      productPointHom_comp_inr]

end ClassicalFPP.ABPTV.CompactRealization

namespace ClassicalFPP.SectionFive
open CategoryTheory AlgebraicGeometry Scheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

theorem quaternionicFactorRealization_injective (p : ℕ) :
    Function.Injective (quaternionicFactorRealization p).point :=
  (Spec.mapMulEquiv (R := ℝ) (S := quaternionicCompactCoordinateAlgebra p) (T := ℝ)).symm.injective

theorem quaternionicProduct_secondCountable (p q : ℕ) :
    SecondCountableTopology (quaternionicProductRealization p q).K := by
  letI := quaternionicCompactProductCoordinate_finiteType (p := p) (q := q)
  exact (quaternionicProductRealization p q).secondCountable
    ((quaternionicFactorRealization p).product_injective (quaternionicFactorRealization q)
      (quaternionicFactorRealization_injective p) (quaternionicFactorRealization_injective q))

end ClassicalFPP.SectionFive
