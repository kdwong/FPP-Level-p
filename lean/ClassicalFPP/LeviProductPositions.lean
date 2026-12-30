import AlgebraicFPP.Symplectic.LeviProductOccurrence
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.LeviCompactTypeCorestriction
import ClassicalFPP.SectionFiveResidualTransfer
import ClassicalFPP.SectionFourOriginalProductHighestFactors
import ClassicalFPP.LeviHighestWeightComparison

/-! The restriction of a selected compact type to the two factors of a Levi. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.SectionThree
open ClassicalFPP.SectionFour TauCeti.Comodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option cleanup.letToHave false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

/-- A compact type specified by its highest weight in a Levi product
occurs on both factors. Keeping the second type fixed, each change
of the first highest weight gives the indicated residual position. -/
theorem product_positions
    {A₀ A₁ A₂ B g₀ l₁ l₂ : Type}
    [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀] [LieAlgebra ℝ g₀]
    [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
    [CommRing A₁] [HopfAlgebra ℝ A₁] [LieRing l₁] [LieAlgebra ℂ l₁]
    [CommRing A₂] [HopfAlgebra ℝ A₂] [LieRing l₂] [LieAlgebra ℂ l₂]
    [CommRing B] [HopfAlgebra ℂ B]
    {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {D : CompactWeightData P}
    {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {C : BottomLayerCartan D Q}
    {X : HC.{0} ρP.pair} {μ : CompactType A₀} {ω : C.Weight} {h23 : ABPTV.Theorem23Statement P}
    {P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) l₁} [P₁.Presentation] {P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) l₂} [P₂.Presentation]
    {γ₁ : PairConjugation P₁} {γ₂ : PairConjugation P₂}
    {J : Representations.{0} P₁} {W : Representations.{0} P₂}
    (I : ABPTV.BottomLayerInput C X) (hμ : I.lowestType = μ) (hω : I.weight = ω)
    (L : LeviProductPresentation (Q.leviPairConjugation C.realAdjoint)
      γ₁ γ₂ (I.selectedLevi h23).inducing J W)
    (pts : CompactRealization γ₁) (real : CompactRealization γ₂) (irr : W.IsIrreducible)
    (δ : CompactType A₁) (σ : CompactType A₂)
    (hbase : ∀ U, IsRationalProductCompactType δ σ U →
      C.IsLeviHighestWeight (productLeviCompactType L.coordinates U) (I.selectedLevi h23).lowestWeight) :
    δ.Occurs J.coaction ∧ ∀ (τ : CompactType A₁) (Δ : C.Weight),
      (∀ T, IsRationalProductCompactType τ σ T →
        C.IsLeviHighestWeight (productLeviCompactType L.coordinates T)
          ((I.selectedLevi h23).lowestWeight + Δ)) →
      ResidualPosition D X μ ω Δ h23 γ₁ J δ τ := by
  let Z := I.selectedLevi h23
  obtain ⟨ε₁, s₁, hc₁, hr₁⟩ := pts
  obtain ⟨ε₂, s₂, hc, hr⟩ := real
  obtain ⟨U, hu⟩ := exists_rationalProductCompactType ε₁ ε₂ s₁ s₂ δ σ
  let T := productLeviCompactType L.coordinates U
  have ht : C.IsLeviHighestWeight T Z.lowestWeight :=
    hbase U hu
  let _ := T.action
  let _ := Z.lowestType.action
  obtain ⟨f, hf⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight
    Z.lowestType.simple T.simple _ Z.lowest.2.1 ht
  have le := leviCompactType_isotypic_le_of_type_surjection Z.lowestType T Z.inducing
    ⟨f.toLinearMap, hf⟩ f.surjective
  obtain ⟨g, hg⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight
    T.simple Z.lowestType.simple _ ht Z.lowest.2.1
  have occ : T.Occurs Z.inducing.coaction := by
    let _ := Z.inducing.coaction
    obtain ⟨j, hj⟩ := Z.lowest.1
    let u : Hom ℂ B (Fin T.dim → ℂ) (Fin Z.lowestType.dim → ℂ) := ⟨g.toLinearMap, hg⟩
    refine ⟨j.comp u, fun hz ↦ hj (LinearMap.ext fun y ↦ ?_)⟩
    obtain ⟨x, rfl⟩ := g.surjective y
    exact LinearMap.congr_fun hz x
  obtain ⟨hd,hs⟩ := (L.occurs_product_iff (.mk ε₁ s₁ hc₁ hr₁) (.mk ε₂ s₂ hc hr) hu).mp occ
  refine ⟨hd, fun τ Δ h ↦ ?_⟩
  obtain ⟨V', hv⟩ := exists_rationalProductCompactType ε₁ ε₂ s₁ s₂ τ σ
  exact .product I hμ hω L (.mk ε₂ s₂ hc hr) irr σ hs U V' hu hv le (h _ hv)

end ClassicalFPP.SectionFive
