import ClassicalFPP.SectionFourActualUnitarySigns
import ClassicalFPP.SectionFourReductiveProductWitness

/-! Directional witnesses on an actual unitary factor, with a fixed
occurring compact type in the complementary factor. -/

noncomputable section
open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

variable {A₁ A₂ g h G K Z : Type u}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [Group G] [Group K]
  [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  [AddCommGroup Z] [Module ℂ Z]
  {P : GKCoordinates (ℂ ⊗[ℝ] A₁) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] A₂) h} [Q.Presentation]
  {p q : ℕ}

/-- A directional witness on the actual unitary factor gives opposite
signs in two actual product compact types. The prescribed occurring
compact type of the complementary factor is retained in both products. -/
theorem actualUnitary_product_directional_witness
    (F : UnitarySignatureContext P p q)
    (Y : Representations.{u} P) (W : Representations.{u} Q)
    (γ : PairConjugation Q)
    (HY : Y.InvariantHermitianForm F.conjugation)
    (HW : W.InvariantHermitianForm γ)
    (hW : W.IsIrreducible) (hHW : HW.toForm ≠ 0)
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (hε₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (hε₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv)
    (hc₂ : ∀ a, Continuous fun l ↦ (ε₂ l).ofConv a)
    (hreal₂ : ∀ l, γ.coordinate.point (ε₂ l) = ε₂ l)
    (c : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z)
    (E : letI := productRationalTensor Y.coaction W.coaction; letI := c
      Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y.V ⊗[ℂ] W.V) Z)
    (B : Z →ₗ⋆[ℂ] Z →ₗ[ℂ] ℂ)
    (hform : ∀ y w, B (E (y ⊗ₜ[ℂ] w)) (E (y ⊗ₜ[ℂ] w)) =
      HY.toForm y y * HW.toForm w w)
    (σ : CompactType A₂) (hσ : σ.Occurs W.coaction)
    (μ : UnitaryWeight p q) (ε : UnitaryDirection) (i : Fin p) (j : Fin q)
    (hpos : F.PositiveOnModule Y HY μ)
    (hw : F.DirectionalWitnessOnModule Y HY μ ε i j) :
    ∃ (hμ : μ.IsDominantIntegral) (hshift : (μ.shift ε i j).IsDominantIntegral),
      ∃ θ₀ θ₁ : CompactType (A₁ ⊗[ℝ] A₂),
        IsRationalProductCompactType (F.compactType μ hμ) σ θ₀ ∧
        IsRationalProductCompactType (F.compactType (μ.shift ε i j) hshift) σ θ₁ ∧
        θ₀.Occurs c ∧ θ₁.Occurs c ∧
        ∃ u v : Z, u ∈ θ₀.isotypic c ∧ v ∈ θ₁.isotypic c ∧
          (B u u).re * (B v v).re < 0 ∧
          IndefiniteOn B (θ₀.isotypic c ⊔ θ₁.isotypic c) := by
  obtain ⟨hμ, hshift, u, hu, v, hv, _, _, hsign⟩ :=
    actualUnitary_directional_sign_vectors F Y HY μ ε i j hpos hw
  obtain ⟨θ₀, θ₁, hθ₀, hθ₁, hocc₀, hocc₁, w, _, _, huθ, hvθ, hop, hindef⟩ :=
    reductiveProduct_opposite_sign_witnesses Y W F.conjugation γ HY HW hW hHW
      ε₁ ε₂ hε₁ hε₂ hc₂ hreal₂ c E B hform
      (F.compactType μ hμ) (F.compactType (μ.shift ε i j) hshift) σ hσ u v hu hv hsign
  exact ⟨hμ, hshift, θ₀, θ₁, hθ₀, hθ₁, hocc₀, hocc₁,
    E (u ⊗ₜ[ℂ] w), E (v ⊗ₜ[ℂ] w), huθ, hvθ, hop, hindef⟩

end ClassicalFPP.SectionFour
