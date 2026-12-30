import AlgebraicFPP.ProductCompact
import AlgebraicFPP.AdjointReal
import ClassicalFPP.SectionTenCompactFactors

/-! The adjoint coaction on the product over the given real form. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV.CompactRealization
open RationalComodule SectionTen

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  {P : CartanPair A g} {Q : CartanPair B h}
  (K : CompactRealization A) (L : CompactRealization B)

local notation "C" => ℂ ⊗[ℝ] A
local notation "E" => productComplexificationLieEquiv g h
local notation "γ" => CoordinateConjugation.complexification A
local notation "κ" => realLieConjugation g
local notation "κ₁" => realLieConjugation h
local notation "κ₂" => realLieConjugation (g × h)
local notation "η" => productPointHom A B K.complexPoints L.complexPoints


theorem product_adjoint (k : K.K) (l : L.K) (x : ℂ ⊗[ℝ] (g × h)) :
    (E) (atPoint ((K.product L).complexPoints (k,l)).ofConv (productCartanPair P Q).adjoint x) =
      (atPoint (K.complexPoints k).ofConv P.adjoint ((E) x).1,
        atPoint (L.complexPoints l).ofConv Q.adjoint ((E) x).2) := by
  rw [product_complexPoints]
  have he := (CompactFactors.original P Q).adjoint ((η) (k,l)).ofConv x
  change (E) (atPoint ((η) (k,l)).ofConv (productCartanPair P Q).adjoint x) =
    atPoint ((η) (k,l)).ofConv (productPairCoordinates P.pairCoordinates Q.pairCoordinates).adjoint
      ((E) x) at he
  rw [he,product_adjoint_atPoint,productPointHom_comp_inl,productPointHom_comp_inr]

include K L in
theorem product_adjoint_real (hp : P.AdjointDefinedOverReal)
    (hq : Q.AdjointDefinedOverReal) :
    (productCartanPair P Q).AdjointDefinedOverReal := by
  apply ((K.product L).adjoint_real_iff).mpr
  rintro ⟨k,l⟩ x
  apply (E).injective
  change (E) _ = (E) _
  rw [product_adjoint K L (P := P) (Q := Q) k l,product_conjugation,product_conjugation,
    product_adjoint K L (P := P) (Q := Q) k l]
  exact Prod.ext (K.adjoint_real_iff.mp hp k _) (L.adjoint_real_iff.mp hq l _)

end ClassicalFPP.ABPTV.CompactRealization
