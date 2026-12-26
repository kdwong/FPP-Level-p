import ClassicalFPP.SectionFiveQuaternionicSimultaneousBlockOccurrence
import ClassicalFPP.SectionFiveQuaternionicBlockNeighbor

/-! Actual compact neighbours furnished by simultaneous quaternionic lowerings. -/

noncomputable section
set_option maxHeartbeats 3200000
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

/-- If both compact rows have dominant lowerings at contents greater than
one, the corresponding product compact type has an actual neighbour for
the original noncompact Cartan summand. The lowered factor highest weights
and both rational product identifications are retained. -/
theorem originalQuaternionic_simultaneous_lowering_native_neighbor
    (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (η : CompactType (quaternionicCompactCoordinateAlgebra (q + 1)))
    (α : Weight (p + 1)) (β : Weight (q + 1))
    (hα : Antitone α) (hβ : Antitone β)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun i ↦ (α i : ℂ))))
    (hη : OriginalCompactTypeHighest q η
      (minusculeRowWeight (fun j ↦ (β j : ℂ))))
    (i : Fin (p + 1)) (j : Fin (q + 1))
    (hi : Antitone (fun k ↦ (α k : ℤ) - if k = i then 1 else 0))
    (hj : Antitone (fun k ↦ (β k : ℤ) - if k = j then 1 else 0))
    (hci : 1 < content (sites α β) (site α i))
    (hcj : 1 < content (sites α β) (site β j)) :
    ∃ (δ θ : CompactType
        (quaternionicCompactProductCoordinateAlgebra (p + 1) (q + 1)))
      (σ₁ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
      (σ₂ : CompactType (quaternionicCompactCoordinateAlgebra (q + 1))),
      SectionFour.IsRationalProductCompactType τ η δ ∧
      SectionFour.IsRationalProductCompactType σ₁ σ₂ θ ∧
      OriginalCompactTypeHighest p σ₁
        (minusculeRowWeight (fun k ↦ (α k : ℂ)) +
          minusculeSignedWeight (Sum.inr i)) ∧
      OriginalCompactTypeHighest q σ₂
        (minusculeRowWeight (fun k ↦ (β k : ℂ)) +
          minusculeSignedWeight (Sum.inr j)) ∧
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
  obtain ⟨σ₁, σ₂, ho₁, ho₂, hw₁, hw₂, θ₀, hθ₀⟩ :=
    originalQuaternionic_simultaneous_block_occurrence τ η α β
      hα hβ hτ hη i j hi hj hci hcj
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
  obtain ⟨δ, Fδ, hFδ⟩ :=
    exists_productCompactType_rational_tensor_isomorphism
      (A₁ := quaternionicCompactCoordinateAlgebra (p + 1))
      (A₂ := quaternionicCompactCoordinateAlgebra (q + 1))
      (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ))
      ε₁ ε₂ h₁ h₂ τ η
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
  have hn := originalQuaternionic_block_neighbor_of_factor_occurrence
    (p + 1) (q + 1) τ η δ θ Fδ hFδ hocc
  exact ⟨δ, θ, σ₁, σ₂, ⟨Fδ, hFδ⟩, ⟨Fθ, hFθ⟩, hw₁, hw₂, hn⟩

end ClassicalFPP.SectionFive
