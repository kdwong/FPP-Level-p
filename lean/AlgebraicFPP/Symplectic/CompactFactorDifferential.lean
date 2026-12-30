import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.SectionFourRationalProductTangent
import ClassicalFPP.ProductRationalCompactIsomorphisms

/-! Compact types and the two tangent projections of a Levi product. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionThree.CompactFactors

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₁ A₂ B : Type} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂] [CommRing B] [HopfAlgebra ℂ B]
  (φ : B ≃ₐc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))

def first : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₁) :=
  coordinateTangentMap (A := ℂ ⊗[ℝ] A₁) (B := B)
    (φ.symm.toBialgHom.comp (productCoordinateInl A₁ A₂))

def second : AlgebraicGroupLieAlgebra ℂ B →ₗ⁅ℂ⁆
    AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A₂) :=
  coordinateTangentMap (A := ℂ ⊗[ℝ] A₂) (B := B)
    (φ.symm.toBialgHom.comp (productCoordinateInr A₁ A₂))

abbrev tangent {C V : Type} [CommRing C] [HopfAlgebra ℂ C]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ C V) :
    AlgebraicGroupLieAlgebra ℂ C →ₗ⁅ℂ⁆ Module.End ℂ V :=
  letI := d
  lieAction (B := C) V

/-- A tensor isomorphism respecting both factors of the differential. -/
def Differential (θ : LeviCompactType B) (δ : CompactType A₁) (σ : CompactType A₂) : Prop :=
  ∃ F : ((Fin δ.dim → ℂ) ⊗[ℂ] (Fin σ.dim → ℂ)) →ₗ[ℂ] (Fin θ.dim → ℂ),
    Function.Bijective F ∧ ∀ X u w,
      tangent θ.action X (F (u ⊗ₜ[ℂ] w)) =
        F (tangent δ.action (first φ X) u ⊗ₜ[ℂ] w + u ⊗ₜ[ℂ] tangent σ.action (second φ X) w)

theorem differential_of_product {δ : CompactType A₁} {σ : CompactType A₂}
    {U : CompactType (A₁ ⊗[ℝ] A₂)} (hU : IsRationalProductCompactType δ σ U) :
    Differential φ (productLeviCompactType φ U) δ σ := by
  letI := productRationalTensor δ.action σ.action
  letI := U.action
  obtain ⟨F,hF⟩ := hU
  refine ⟨F.toLinearMap,hF,fun X u w ↦ ?_⟩
  let f := φ.symm.toBialgHom
  have h := transportedRationalCoaction_tangent U.action f X (F (u ⊗ₜ[ℂ] w))
  have h' := rationalLinearMap_tangent (productRationalTensor δ.action σ.action)
    U.action F.toLinearMap F.map_coact (coordinateTangentMap f X) (u ⊗ₜ[ℂ] w)
  have ht := transportedRationalCoaction_tangent
    (productRationalTensor δ.action σ.action) f X (u ⊗ₜ[ℂ] w)
  exact h.trans (h'.trans (congrArg F.toLinearMap (ht.symm.trans
    (transportedProductRationalTensor_tangent δ.action σ.action f X u w))))

/-- A compact type in the original coordinates gives a compact type
in product coordinates on the same vector space. -/
def on_product (θ : LeviCompactType B) : CompactType (A₁ ⊗[ℝ] A₂) where
  dim := θ.dim
  action := corestrictRationalComodule (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ.toBialgHom.toCoalgHom θ.action
  simple := by
    letI := θ.action
    letI := corestrictRationalComodule (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ.toBialgHom.toCoalgHom θ.action
    let E := corestrictSubcomoduleOrderIso (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ.toBialgHom.toCoalgHom φ.injective θ.action
    refine ⟨θ.simple.1,fun S ↦ ?_⟩
    rcases θ.simple.2 (E.symm S) with h | h
    · exact .inl ((E.apply_symm_apply S).symm.trans ((congrArg E h).trans E.map_bot))
    · exact .inr ((E.apply_symm_apply S).symm.trans ((congrArg E h).trans E.map_top))

theorem recover (θ : LeviCompactType B) :
    productLeviCompactType φ (on_product φ θ) = θ := by
  cases θ with
  | mk n d s =>
    have he := corestrictRationalComodule_equiv_cancel (C := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ d
    simp only [productLeviCompactType,on_product,he]

theorem decompose {G K : Type} [Group G] [Group K]
    (ε₁ : G →* WithConv ((ℂ ⊗[ℝ] A₁) →ₐ[ℂ] ℂ))
    (ε₂ : K →* WithConv ((ℂ ⊗[ℝ] A₂) →ₐ[ℂ] ℂ))
    (h₁ : SeparatingPointFamily fun k ↦ (ε₁ k).ofConv)
    (h₂ : SeparatingPointFamily fun l ↦ (ε₂ l).ofConv) (θ : LeviCompactType B) :
    ∃ (δ : CompactType A₁) (σ : CompactType A₂), Differential φ θ δ σ := by
  obtain ⟨δ,σ,F,hF⟩ := productCompactType_rational_tensor_isomorphism ε₁ ε₂ h₁ h₂
    (on_product φ θ)
  refine ⟨δ,σ,?_⟩
  have h : IsRationalProductCompactType δ σ (on_product φ θ) := ⟨F,hF⟩
  have k := differential_of_product φ h
  rwa [recover] at k

end ClassicalFPP.SectionThree.CompactFactors
