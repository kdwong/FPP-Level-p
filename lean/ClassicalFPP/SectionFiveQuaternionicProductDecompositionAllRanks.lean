import ClassicalFPP.SectionFiveQuaternionicFixedBaseNeighbor

/-! Rational compact tensor decomposition, including zero-rank factors. -/

noncomputable section
open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

/-- The original compact product decomposes rationally into its two
factor compact types in every rank, including either empty factor. -/
theorem originalQuaternionic_compactType_product_decomposition_all_ranks
    (a b : ℕ) (δ : CompactType (quaternionicCompactProductCoordinateAlgebra a b)) :
    ∃ (τ : CompactType (quaternionicCompactCoordinateAlgebra a))
      (η : CompactType (quaternionicCompactCoordinateAlgebra b)),
      SectionFour.IsRationalProductCompactType τ η δ := by
  let B₁ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra a
  let B₂ := ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra b
  let ε₁ : WithConv (B₁ →ₐ[ℂ] ℂ) →* WithConv (B₁ →ₐ[ℂ] ℂ) := MonoidHom.id _
  let ε₂ : WithConv (B₂ →ₐ[ℂ] ℂ) →* WithConv (B₂ →ₐ[ℂ] ℂ) := MonoidHom.id _
  have h₁ : SeparatingPointFamily (fun k : WithConv (B₁ →ₐ[ℂ] ℂ) ↦ (ε₁ k).ofConv) :=
    fun x y h ↦ quaternionicCompactAlgebraicPointsSeparate a x y
      (fun f ↦ h (WithConv.toConv f))
  have h₂ : SeparatingPointFamily (fun k : WithConv (B₂ →ₐ[ℂ] ℂ) ↦ (ε₂ k).ofConv) :=
    fun x y h ↦ quaternionicCompactAlgebraicPointsSeparate b x y
      (fun f ↦ h (WithConv.toConv f))
  obtain ⟨τ, η, F, hF⟩ := productCompactType_rational_tensor_isomorphism
    (A₁ := quaternionicCompactCoordinateAlgebra a) (A₂ := quaternionicCompactCoordinateAlgebra b)
    (G := WithConv (B₁ →ₐ[ℂ] ℂ)) (H := WithConv (B₂ →ₐ[ℂ] ℂ)) ε₁ ε₂ h₁ h₂ δ
  exact ⟨τ, η, F, hF⟩

end ClassicalFPP.SectionFive
