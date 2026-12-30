import ClassicalFPP.SectionFourReductiveProductHermitian

/-! Factorization in fixed compact coordinates with a prescribed invariant form. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

variable {A₁ A₂ g h : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  {Q₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [Q₁.Presentation] {Q₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) h} [Q₂.Presentation]

variable {G H : Type u} [Group G] [Group H]
  [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [BorelSpace (G × H)]

theorem reductiveProduct_factorization_at_coaction
    (γ₁ : PairConjugation Q₁) (γ₂ : PairConjugation Q₂)
    (γ : PairConjugation (B := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (g := g × h) (productPairCoordinates Q₁ Q₂))
    (hγ : ProductConjugationCompatibility γ₁ γ₂ γ)
    (X : Representations.{u} (productPairCoordinates Q₁ Q₂))
    (hX : X.IsIrreducible) (hadm : HasFiniteMultiplicities X.coaction)
    (d : RationalRepresentation (A₁ ⊗[ℝ] A₂) X.V) (hd : X.coaction = d)
    (H₀ : X.V →ₗ⋆[ℂ] X.V →ₗ[ℂ] ℂ) (hne : H₀ ≠ 0)
    (hf : ∃ K : X.InvariantHermitianForm γ, K.toForm = H₀)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : H →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hc₁ : ∀ a, Continuous fun k ↦ (ε₁ k).ofConv a)
    (hc₂ : ∀ a, Continuous fun l ↦ (ε₂ l).ofConv a)
    (hreal : ∀ k, γ₁.coordinate.point (ε₁ k) = ε₁ k) :
    ∃ (Y₁ : Representations.{u} Q₁) (Y₂ : Representations.{u} Q₂),
      Y₁.IsHarishChandra ∧ Y₁.IsIrreducible ∧ Y₂.IsHarishChandra ∧ Y₂.IsIrreducible ∧
      ∃ (H₁ : Y₁.InvariantHermitianForm γ₁) (H₂ : Y₂.InvariantHermitianForm γ₂),
        H₁.toForm ≠ 0 ∧ H₂.toForm ≠ 0 ∧
        letI := productRationalTensor Y₁.coaction Y₂.coaction
        letI := d
        ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y₁.V ⊗[ℂ] Y₂.V) X.V,
          Function.Bijective F ∧
          (∀ z t v w, F (Y₁.action z v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] Y₂.action t w) =
            X.action (z, t) (F (v ⊗ₜ[ℂ] w))) ∧
          ∀ v v' w w', H₀ (F (v ⊗ₜ[ℂ] w)) (F (v' ⊗ₜ[ℂ] w')) =
            H₁.toForm v v' * H₂.toForm w w' := by
  obtain ⟨K,hK⟩ := hf
  subst d
  subst H₀
  exact reductiveProduct_hermitian_tensor_decomposition γ₁ γ₂ γ hγ X hX hadm
    K hne ε₁ ε₂ hε₁ hε₂ hc₁ hc₂ hreal

end ClassicalFPP.SectionFour
