import ClassicalFPP.SectionFiveQuaternionicCompactWeightData
import ClassicalFPP.SectionFiveQuaternionicNeighbor

/-! The tensor-neighbour assertion for the constructed original weight data. -/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule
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

/-- An occurrence in the compact type tensored with the two defining
representations is a neighbour for the original quaternionic compact
weight data. -/
theorem originalQuaternionic_native_neighbor_of_tensor
    (δ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q)) :
    let c := productRationalTensor
      (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
    letI := δ.action
    letI := c
    θ.Occurs (TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (Fin δ.dim → ℂ) ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ))) →
    (originalQuaternionicCompactWeightData p q).IsNeighbor δ θ :=
  originalQuaternionic_neighbor_of_tensor p q
    (originalQuaternionicCompactWeightData p q) δ θ

end ClassicalFPP.SectionFive
