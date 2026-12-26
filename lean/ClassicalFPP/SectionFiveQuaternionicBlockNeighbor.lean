import ClassicalFPP.ProductRationalTensorInterchange
import ClassicalFPP.RationalTensorOccurrenceTransport
import ClassicalFPP.SectionFiveQuaternionicNativeNeighbor

/-! Neighbours supplied by the two block-indexed defining factors. -/

noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open ClassicalFPP.SectionSix
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin p) (Fin q)
local notation "hε" => signaturePlaneSign_square (Fin p) (Fin q)

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- An occurrence in the product of the two block defining tensor
representations is a neighbour of the corresponding original compact
product type. -/
theorem originalQuaternionic_block_neighbor_of_factor_occurrence
    (τ : CompactType (quaternionicCompactCoordinateAlgebra p))
    (η : CompactType (quaternionicCompactCoordinateAlgebra q))
    (δ θ : CompactType (quaternionicCompactProductCoordinateAlgebra p q))
    (Fδ : letI := productRationalTensor τ.action η.action
      letI := δ.action
      Hom ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
        ((Fin τ.dim → ℂ) ⊗[ℂ] (Fin η.dim → ℂ)) (Fin δ.dim → ℂ))
    (hFδ : Function.Bijective Fδ) :
    letI := τ.action
    letI := η.action
    letI := quaternionicCompactBlockDefining p
    letI := quaternionicCompactBlockDefining q
    let s₁ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra p)
      (Fin τ.dim → ℂ) (Fin p ⊕ Fin p → ℂ)
    let s₂ := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra q)
      (Fin η.dim → ℂ) (Fin q ⊕ Fin q → ℂ)
    θ.Occurs (productRationalTensor s₁ s₂) →
      (originalQuaternionicCompactWeightData p q).IsNeighbor δ θ := by
  letI := τ.action
  letI := η.action
  letI := quaternionicCompactBlockDefining p
  letI := quaternionicCompactBlockDefining q
  intro s₁ s₂ hocc
  let B₁ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra p
  let B₂ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra q
  let ε₁ : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B₁ →ₐ[ℂ] ℂ) := MonoidHom.id _
  let ε₂ : WithConv (B₂ →ₐ[ℂ] ℂ) →* WithConv (B₂ →ₐ[ℂ] ℂ) := MonoidHom.id _
  have h₁ : SeparatingPointFamily (fun k : WithConv (B₁ →ₐ[ℂ] ℂ) ↦
      (ε₁ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate p a b
      (fun f ↦ h (WithConv.toConv f))
  have h₂ : SeparatingPointFamily (fun k : WithConv (B₂ →ₐ[ℂ] ℂ) ↦
      (ε₂ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate q a b
      (fun f ↦ h (WithConv.toConv f))
  let b := productRationalTensor τ.action η.action
  let c := productRationalTensor
    (quaternionicCompactBlockDefining p) (quaternionicCompactBlockDefining q)
  letI := b
  letI := c
  letI := δ.action
  have hint := occurs_productRationalTensor_interchange
    (A₁ := quaternionicCompactCoordinateAlgebra p)
    (A₂ := quaternionicCompactCoordinateAlgebra q)
    (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
    ε₁ ε₂ h₁ h₂
    τ.action (quaternionicCompactBlockDefining p)
    η.action (quaternionicCompactBlockDefining q) θ hocc
  have hδ : θ.Occurs (TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra p q)
      (Fin δ.dim → ℂ)
      ((Fin p ⊕ Fin p → ℂ) ⊗[ℂ] (Fin q ⊕ Fin q → ℂ))) :=
    (compactType_occurs_tensor_bijective_left_iff b δ.action c Fδ hFδ θ).mp hint
  exact originalQuaternionic_native_neighbor_of_tensor p q δ θ hδ

end ClassicalFPP.SectionFive
