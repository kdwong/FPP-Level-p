import ClassicalFPP.SectionSevenLeviCover
import ClassicalFPP.ProductRationalOccurrences
import ClassicalFPP.RationalFirstLevelTransport
import ClassicalFPP.SectionThreeLeviProductTransfer

/-! Factorization of any occurring compact Levi type across a
product presentation or a covering presentation. -/

noncomputable section
open Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.SectionFive
open ClassicalFPP.SectionSeven TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 460000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP

variable {A₁ A₂ B g₁ g₂ g : Type}
  [CommRing A₁] [HopfAlgebra ℝ A₁] [CommRing A₂] [HopfAlgebra ℝ A₂]
  [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₁] [LieAlgebra ℂ g₁] [LieRing g₂] [LieAlgebra ℂ g₂]
  [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates B g} [P.Presentation]
  {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂} [P₂.Presentation]
  {Γ : PairConjugation P} {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
  {Z : Representations.{0} P} {J : Representations.{0} P₁} {W : Representations.{0} P₂}

local notation "Bprod" => ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)

private theorem product_occurrences (k : CompactRealization γ₁) (m : CompactRealization γ₂)
    (T : CompactType (A₁ ⊗[ℝ] A₂)) (h : T.Occurs (productRationalTensor J.coaction W.coaction)) :
    ∃ τ σ, IsRationalProductCompactType τ σ T ∧ τ.Occurs J.coaction ∧ σ.Occurs W.coaction := by
  obtain ⟨ε₁,s₁,_,_⟩ := k
  obtain ⟨ε₂,s₂,_,_⟩ := m
  obtain ⟨τ,σ,F,hF⟩ := productCompactType_rational_tensor_isomorphism ε₁ ε₂ s₁ s₂ T
  exact ⟨τ,σ,⟨F,hF⟩,
    (occurs_productRationalTensor_iff ε₁ ε₂ s₁ s₂ τ σ T F hF J.coaction W.coaction).mp h⟩

/-- The product factors of an occurring type on the double cover
occur in the two actual inducing modules. -/
theorem SectionSeven.LeviCover.compact_factors (L : LeviCover Γ γ₁ γ₂ Z J W)
    (k : CompactRealization γ₁) (m : CompactRealization γ₂)
    (T : LeviCompactType B) (h : T.Occurs Z.coaction) :
    ∃ τ σ, IsRationalProductCompactType τ σ (L.liftType T) ∧
      τ.Occurs J.coaction ∧ σ.Occurs W.coaction := by
  have ho : (L.liftType T).Occurs L.pull.coaction := by
    unfold SectionSeven.LeviCover.pull
    rw [L.map.pull_coaction Z]
    exact (LeviCompactType.occurs_corestrict_iff L.map.coordinates.toCoalgHom
      L.map.injective T Z.coaction).mpr h
  exact product_occurrences (J := J) (W := W) k m (L.liftType T)
    ((compactType_occurs_iff_of_bijectiveRationalHom (A := A₁ ⊗[ℝ] A₂)
      (productRationalTensor J.coaction W.coaction) L.pull.coaction L.tensor
      L.bijective (L.liftType T)).mpr ho)

private theorem productTensorOccurrence
    (L : LeviProductPresentation Γ γ₁ γ₂ Z J W) (U : CompactType (A₁ ⊗[ℝ] A₂))
    (h : U.Occurs (corestrictRationalComodule (C := B) (D := Bprod)
      L.coordinates.toBialgHom.toCoalgHom Z.coaction)) :
    U.Occurs (productRationalTensor J.coaction W.coaction) := by
  let ρ : RationalRepresentation (A₁ ⊗[ℝ] A₂) Z.V :=
    corestrictRationalComodule (C := B) (D := Bprod)
      L.coordinates.toBialgHom.toCoalgHom Z.coaction
  have h₁ : U.Occurs L.productModule.coaction :=
    (compactType_occurs_iff_of_bijectiveRationalHom (A := A₁ ⊗[ℝ] A₂)
      (U := L.productModule.V) (V := Z.V)
      L.productModule.coaction ρ L.intoOriginal L.into_bijective U).mpr h
  exact (compactType_occurs_iff_of_bijectiveRationalHom (A := A₁ ⊗[ℝ] A₂)
      (U := J.V ⊗[ℂ] W.V) (V := L.productModule.V)
      (productRationalTensor J.coaction W.coaction) L.productModule.coaction L.into_tensor
        L.tensor_bijective U).mpr h₁

private theorem occurs_lifted {A V : Type}
    [CommRing A] [HopfAlgebra ℝ A] [AddCommGroup V] [Module ℂ V]
    (φ : B →ₗc[ℂ] (ℂ ⊗[ℝ] A)) (hi : Function.Injective φ)
    (T : LeviCompactType B) (ρ : TauCeti.Comodule ℂ B V) (h : T.Occurs ρ) :
    (liftedType φ hi T).Occurs (corestrictRationalComodule φ ρ) :=
  (LeviCompactType.occurs_corestrict_iff φ hi T ρ).mpr h

/-- The analogous statement for a direct product. -/
theorem SectionThree.LeviProductPresentation.compact_factors
    (L : LeviProductPresentation Γ γ₁ γ₂ Z J W)
    (k : CompactRealization γ₁) (m : CompactRealization γ₂)
    (T : LeviCompactType B) (h : T.Occurs Z.coaction) :
    ∃ τ σ, IsRationalProductCompactType τ σ
      (liftedType L.coordinates.toBialgHom.toCoalgHom L.coordinates.injective T) ∧
      τ.Occurs J.coaction ∧ σ.Occurs W.coaction := by
  exact product_occurrences (J := J) (W := W) k m _
    (productTensorOccurrence L _ (occurs_lifted (A := A₁ ⊗[ℝ] A₂)
      L.coordinates.toBialgHom.toCoalgHom L.coordinates.injective T Z.coaction h))

end ClassicalFPP
