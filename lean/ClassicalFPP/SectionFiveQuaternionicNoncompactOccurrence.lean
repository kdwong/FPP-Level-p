import ClassicalFPP.SectionFiveQuaternionicNoncompactRationalHom
import ClassicalFPP.SectionFourOriginalProductHighestFactors

/-! Transfer of rational compact occurrence to the actual noncompact
Cartan summand. -/

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open ClassicalFPP.SectionSix TauCeti.Comodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct
namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Occurrence in the compact type tensored with the defining product
representation implies occurrence in the compact type tensored with the
original noncompact Cartan summand. -/
theorem originalQuaternionic_noncompact_occurrence_of_tensor
    (δ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) :
    let P := originalQuaternionicSymplecticCartanPair p q
    let c := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    let d := P.noncompactAdjointComodule
      (quaternionicCompactProductAlgebraicPointsSeparate p q)
    letI := δ.action
    letI := c
    let c₁ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (Fin δ.dim → ℂ) ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ))
    letI := d
    let d₁ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (Fin δ.dim → ℂ) P.p
    θ.Occurs c₁ → θ.Occurs d₁ := by
  intro P c d c₁ d₁ hocc
  letI := δ.action
  letI := c
  letI := d
  let F := originalQuaternionicNoncompactTensorHom p q
  let G := Hom.tensorMap (Hom.id ℂ
    (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
    (Fin δ.dim → ℂ)) F
  have hG : Function.Injective G.toLinearMap := by
    rw [Hom.tensorMap_toLinearMap]
    change Function.Injective (TensorProduct.map LinearMap.id
      (originalQuaternionicNoncompactTensorEquiv p q).toLinearMap)
    exact (TensorProduct.congr (LinearEquiv.refl ℂ (Fin δ.dim → ℂ))
      (originalQuaternionicNoncompactTensorEquiv p q)).injective
  exact compactType_occurs_rationalHom c₁ d₁ G hG θ hocc

end ClassicalFPP.SectionFive
