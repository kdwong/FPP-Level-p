import AlgebraicFPP.GeneralLowest
import AlgebraicFPP.Normalization
import AlgebraicFPP.Main
import ClassicalFPP.OriginalProductFirstLevel
import ClassicalFPP.SectionTenTensorCharacter

/-! The signature argument in Corollary 10.2. -/
noncomputable section
open Langlands.HarishChandra LieAlgebra Langlands.RealCoveringGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.ABPTV
open RationalComodule SectionTen SectionTen.ProductSystem

variable {A B g h : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)] [IsKilling ℂ (ℂ ⊗[ℝ] (g × h))]
  {P : CartanPair A g} [ρ₁ : P.pairCoordinates.Presentation] {Q : CartanPair B h} [ρ₂ : Q.pairCoordinates.Presentation]
  [ρ : (productCartanPair P Q).pairCoordinates.Presentation]
  (D : CompactWeightData P) (D' : CompactWeightData Q)
  (C : PositiveCartan (ℂ ⊗[ℝ] g)) (C' : PositiveCartan (ℂ ⊗[ℝ] h))

local notation "E" => productComplexificationLieEquiv g h
local notation "J" => positive (E) C C'


/-- A tensor decomposition intertwines the rational actions and the Lie actions. -/
def TensorDecomposition (X : HC.{0} ρ.pair) (Y : HC.{0} ρ₁.pair) (Z : HC.{0} ρ₂.pair) : Prop :=
  letI := productRationalTensor (inCoordinates (P := P.pairCoordinates) ρ₁ Y).coaction (inCoordinates (P := Q.pairCoordinates) ρ₂ Z).coaction
  letI := (inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
  ∃ F : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (Y.obj.V ⊗[ℂ] Z.obj.V) X.obj.V,
    Function.Bijective F ∧
    ∀ z t u v, F (Y.obj.lieAction z u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Z.obj.lieAction t v) =
      X.obj.lieAction ((E).symm (z,t)) (F (u ⊗ₜ[ℂ] v))

variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)] [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] B)]
  (K : CompactRealization A) (L : CompactRealization B)
  [SecondCountableTopology L.K] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
  (X : HC.{0} ρ.pair)

include K L in
/-- Under the first-level assertions on the two factors, either the
product form has both signs on its first level or a factor in an actual
tensor decomposition is properly induced in weakly good range. -/
theorem product_alternative
    (h₁ : PresentedFirstLevelAssertion (T := ρ₁) D C) (h₂ : PresentedFirstLevelAssertion (T := ρ₂) D' C')
    (H : InvariantHermitianForm (P := (productCartanPair P Q)) ρ X) (Λ : (J).DominantRealParameter)
    (hX : (inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).IsIrreducible) (hH : H.Nondegenerate)
    (hχ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) (hout : Λ.OutsideFPP) :
    IndefiniteOn H.toForm (firstLevel ρ (productCompactWeightData D D' ha hb) X) ∨
    ∃ (Y : HC.{0} ρ₁.pair) (Z : HC.{0} ρ₂.pair),
      (inCoordinates (P := P.pairCoordinates) ρ₁ Y).IsIrreducible ∧ (inCoordinates (P := Q.pairCoordinates) ρ₂ Z).IsIrreducible ∧ TensorDecomposition X Y Z ∧
      HasInfinitesimalCharacter Y.obj.lieAction (firstParameter (E) C C' Λ).centralCharacter ∧
      HasInfinitesimalCharacter Z.obj.lieAction (secondParameter (E) C C' Λ).centralCharacter ∧
      (HasProperWeaklyGoodRangeRealization (P := P) ρ₁ Y ∨ HasProperWeaklyGoodRangeRealization (P := Q) ρ₂ Z) := by
  let _ : MeasurableSpace K.K := borel K.K
  let _ : BorelSpace K.K := ⟨rfl⟩
  let _ : MeasurableSpace L.K := borel L.K
  let _ : BorelSpace L.K := ⟨rfl⟩
  let ε := (complexPointHom A).comp K.point
  let η := (complexPointHom B).comp L.point
  have hn : H.toForm ≠ 0 := by
    intro he
    obtain ⟨x,y,hne⟩ := hX.1
    have hz (v : X.obj.V) : v = 0 := hH.1 v (by rw [he]; intro; rfl)
    exact hne ((hz x).trans (hz y).symm)
  obtain ⟨Y,Z,H₁,H₂,hY,hZ,hH₁,hH₂,F,hF,hd,hform⟩ :=
    originalProduct_hermitian_tensor_decomposition P Q X hX H hn ε η K.separating L.separating
      K.regular L.regular (fun k ↦ (K.point k).ofConv) (fun _ ↦ rfl)
  let _ : Nontrivial Y.obj.V := hY.1
  let _ : Nontrivial Z.obj.V := hZ.1
  let _ := productRationalTensor (inCoordinates (P := P.pairCoordinates) ρ₁ Y).coaction (inCoordinates (P := Q.pairCoordinates) ρ₂ Z).coaction
  let _ := (inCoordinates (P := (productCartanPair P Q).pairCoordinates) ρ X).coaction
  obtain ⟨hχ₁,hχ₂⟩ := tensor_character (E) C C' Y.obj.lieAction Z.obj.lieAction X.obj.lieAction
    F.toLinearMap hF.1 hd Λ hχ
  by_cases hw : HasProperWeaklyGoodRangeRealization (P := P) ρ₁ Y ∨ HasProperWeaklyGoodRangeRealization (P := Q) ρ₂ Z
  · exact .inr ⟨Y,Z,hY,hZ,⟨F,hF,hd⟩,hχ₁,hχ₂,hw⟩
  obtain ⟨τ,hτ⟩ := D.exists_lowest (inCoordinates (P := P.pairCoordinates) ρ₁ Y).coaction
  obtain ⟨σ,hσ⟩ := D'.exists_lowest (inCoordinates (P := Q.pairCoordinates) ρ₂ Z).coaction
  left
  refine indefinite_firstNoncompactLevel_product ε η K.separating L.separating
    (fun k ↦ (K.point k).ofConv) (fun k ↦ (L.point k).ofConv) (fun _ ↦ rfl) (fun _ ↦ rfl)
    K.regular L.regular D D' ha hb Y Z X hY hZ H₁ H₂ H hH₁ hH₂ F hF
    (fun u v ↦ hform u u v v) hτ hσ ?_
  rcases (outside_iff (E) C C' Λ).mp hout with h|h
  · exact .inl (h₁ Y H₁ _ hY (H₁.nondegenerate_of_irreducible ε K.separating
      (fun k ↦ (K.point k).ofConv) (fun _ ↦ rfl) hY hH₁) hχ₁ (fun h ↦ hw (.inl h)) h)
  exact .inr (h₂ Z H₂ _ hZ (H₂.nondegenerate_of_irreducible η L.separating
    (fun k ↦ (L.point k).ofConv) (fun _ ↦ rfl) hZ hH₂) hχ₂ (fun h ↦ hw (.inr h)) h)

end ClassicalFPP.ABPTV
