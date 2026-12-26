import ClassicalFPP.SectionFiveQuaternionicNoncompactColinear

/-! The rational isomorphism from the defining tensor product to the
original noncompact Cartan summand. -/

noncomputable section
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ClassicalFPP ClassicalFPP.SectionFive ClassicalFPP.RationalComodule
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

/-- The linear tensor equivalence, regarded as a rational compact
intertwiner. -/
def originalQuaternionicNoncompactTensorHom :
    let P := originalQuaternionicSymplecticCartanPair p q
    letI := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    letI := P.noncompactAdjointComodule
      (quaternionicCompactProductAlgebraicPointsSeparate p q)
    Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ)) P.p := by
  let P := originalQuaternionicSymplecticCartanPair p q
  letI := productRationalTensor
    (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
  letI := P.noncompactAdjointComodule
    (quaternionicCompactProductAlgebraicPointsSeparate p q)
  exact ⟨(originalQuaternionicNoncompactTensorEquiv p q).toLinearMap,
    originalQuaternionicNoncompactTensorEquiv_colinear p q⟩

/-- The rational intertwiner is bijective. -/
theorem originalQuaternionicNoncompactTensorHom_bijective (p q : ℕ) :
    let P := originalQuaternionicSymplecticCartanPair p q
    letI := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    letI := P.noncompactAdjointComodule
      (quaternionicCompactProductAlgebraicPointsSeparate p q)
    Function.Bijective (originalQuaternionicNoncompactTensorHom p q).toLinearMap := by
  intro P
  exact (originalQuaternionicNoncompactTensorEquiv p q).bijective

end ClassicalFPP.SectionFive
