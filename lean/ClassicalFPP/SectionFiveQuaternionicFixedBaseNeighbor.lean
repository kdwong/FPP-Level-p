import ClassicalFPP.SectionFiveQuaternionicSignedBlockOccurrence
import ClassicalFPP.SectionFiveQuaternionicBlockNeighbor

/-! Signed neighbours of a specified original compact product type. -/

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open ClassicalFPP.SectionSix
open LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable (p q : ℕ)
local notation "ε" => signaturePlaneSign (Fin (p + 1)) (Fin (q + 1))
local notation "hε" => signaturePlaneSign_square (Fin (p + 1)) (Fin (q + 1))

private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε hε

private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) :=
  isKilling_complexification

/-- Every compact type of the original quaternionic product is rationally
isomorphic to an external tensor product of factor compact types. -/
theorem originalQuaternionic_compactType_product_decomposition
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1))) :
    ∃ (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType τ η δ := by
  let B₁ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1)
  let B₂ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1)
  let ε₁ : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B₁ →ₐ[ℂ] ℂ) := MonoidHom.id _
  let ε₂ : WithConv (B₂ →ₐ[ℂ] ℂ) →* WithConv (B₂ →ₐ[ℂ] ℂ) := MonoidHom.id _
  have h₁ : SeparatingPointFamily (fun k : WithConv (B₁ →ₐ[ℂ] ℂ) ↦
      (ε₁ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate (p + 1) a b
      (fun f ↦ h (WithConv.toConv f))
  have h₂ : SeparatingPointFamily (fun k : WithConv (B₂ →ₐ[ℂ] ℂ) ↦
      (ε₂ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate (q + 1) a b
      (fun f ↦ h (WithConv.toConv f))
  obtain ⟨τ, η, F, hF⟩ :=
    productCompactType_rational_tensor_isomorphism
      (A₁ := quaternionicCompactCoordinateAlgebra (p + 1))
      (A₂ := quaternionicCompactCoordinateAlgebra (q + 1))
      (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
      ε₁ ε₂ h₁ h₂ δ
  exact ⟨τ, η, F, hF⟩

/-- Any specified compact type rationally isomorphic to the product of
the two factor types has a neighbour of each dominant nonnegative pair
of signed shifts. -/
theorem originalQuaternionic_signed_neighbor_of_product_base
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (δ : CompactType (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
    (hδ : SectionFour.IsRationalProductCompactType τ η δ)
    (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun i ↦ (α i : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun j ↦ (β j : ℂ))))
    (s : Fin (p + 1) ⊕ Fin (p + 1))
    (t : Fin (q + 1) ⊕ Fin (q + 1))
    (hs : Antitone (minusculeShift α s) ∧
      ∀ k, 0 ≤ minusculeShift α s k)
    (ht : Antitone (minusculeShift β t) ∧
      ∀ k, 0 ≤ minusculeShift β t k) :
    ∃ (θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType σ₁ σ₂ θ ∧
      OriginalCompactTypeHighest p σ₁
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
          minusculeSignedWeight s) ∧
      OriginalCompactTypeHighest q σ₂
        (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
          minusculeSignedWeight t) ∧
      (originalQuaternionicCompactWeightData (p + 1) (q + 1)).IsNeighbor δ θ := by
  letI := τ.action
  letI := η.action
  letI := quaternionicCompactBlockDefining (p + 1)
  letI := quaternionicCompactBlockDefining (q + 1)
  let d₁ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
    (Fin τ.dim → ℂ) (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
  let d₂ := TauCeti.Comodule.tensor ℂ
    (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1))
    (Fin η.dim → ℂ) (Fin (q + 1) ⊕ Fin (q + 1) → ℂ)
  obtain ⟨σ₁, ho₁, hw₁⟩ :=
    originalCompactType_signed_block_occurs τ α hα hτ s hs
  obtain ⟨σ₂, ho₂, hw₂⟩ :=
    originalCompactType_signed_block_occurs η β hβ hη t ht
  let B₁ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1)
  let B₂ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (q + 1)
  let ε₁ : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B₁ →ₐ[ℂ] ℂ) := MonoidHom.id _
  let ε₂ : WithConv (B₂ →ₐ[ℂ] ℂ) →* WithConv (B₂ →ₐ[ℂ] ℂ) := MonoidHom.id _
  have h₁ : SeparatingPointFamily (fun k : WithConv (B₁ →ₐ[ℂ] ℂ) ↦
      (ε₁ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate (p + 1) a b
      (fun f ↦ h (WithConv.toConv f))
  have h₂ : SeparatingPointFamily (fun k : WithConv (B₂ →ₐ[ℂ] ℂ) ↦
      (ε₂ k).ofConv) := by
    intro a b h
    exact quaternionicCompactAlgebraicPointsSeparate (q + 1) a b
      (fun f ↦ h (WithConv.toConv f))
  obtain ⟨θ, Fθ, hFθ⟩ :=
    exists_productCompactType_rational_tensor_isomorphism
      (A₁ := quaternionicCompactCoordinateAlgebra (p + 1))
      (A₂ := quaternionicCompactCoordinateAlgebra (q + 1))
      (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
      ε₁ ε₂ h₁ h₂ σ₁ σ₂
  have hocc : θ.Occurs (productRationalTensor d₁ d₂) :=
    (occurs_productRationalTensor_iff
      (A₁ := quaternionicCompactCoordinateAlgebra (p + 1))
      (A₂ := quaternionicCompactCoordinateAlgebra (q + 1))
      (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
      ε₁ ε₂ h₁ h₂ σ₁ σ₂ θ
      Fθ hFθ d₁ d₂).mpr ⟨ho₁, ho₂⟩
  obtain ⟨Fδ, hFδ⟩ := hδ
  have hn := originalQuaternionic_block_neighbor_of_factor_occurrence
    (p + 1) (q + 1) τ η δ θ Fδ hFδ hocc
  exact ⟨θ, σ₁, σ₂, ⟨Fθ, hFθ⟩, hw₁, hw₂, hn⟩

end ClassicalFPP.SectionFive
