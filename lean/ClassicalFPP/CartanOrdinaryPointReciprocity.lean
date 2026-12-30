import ClassicalFPP.CartanOrdinaryReciprocity
import SharedGK.RationalRepresentations.SeparatingPoints

/-! Evaluation on the inducing fibre at separating compact points. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv Representation
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {M : GKCoordinates B l} [M.Presentation]
  (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)
  {K : Type u} [Group K] (κ : K →* WithConv (B →ₐ[ℂ] ℂ))
  {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- The compact type, restricted to the compact inducing group. -/
def inducingRestriction (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    Representation ℂ K V :=
  letI := c
  (pointRepresentation (TauCeti.Comodule.Corestrict (M := V)
    N.parabolicData.compact.coordinate.toCoalgHom)).comp κ

/-- Frobenius reciprocity for normalized ordinary induction. Evaluation
on the fibre gives the displayed equivalence for every compact type.
The parameter character need only be trivial on the compact subgroup. -/
theorem ordinaryPointReciprocity
    (hκ : SeparatingPointFamily fun k ↦ (κ k).ofConv)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hinter : ∀ x : N.parabolicData.parabolic, x.val ∈ P.k →
      x ∈ N.parabolicData.parabolicPair.inclusion.range)
    (ξ : PairCharacter N.parabolicData.parabolicPair) (hξ : (ξ.value : B) = 1)
    (Z : Representations M) (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) V) :
    let X := (N.parameterFunctor ξ P.preservesBracket).obj Z
    letI := c
    letI := X.coaction
    ∃ E : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V X.V ≃ₗ[ℂ]
      (inducingRestriction N κ c).IntertwiningMap ((pointRepresentation Z.coaction).comp κ),
      ∀ f v, E f v = N.parameterEvaluation P.preservesBracket ξ Z (f v) := by
  intro X
  letI := c
  letI := X.coaction
  let W := pairCharacterTwist ξ (N.inflationFunctor.obj Z)
  let d := TauCeti.Comodule.Corestrict (M := V) N.parabolicData.compact.coordinate.toCoalgHom
  letI := d
  let E := N.parameterEvaluationCompactHom P.preservesBracket ξ Z c
  have hE := P.ordinaryParameterEvaluation_bijective M N hA hspan hinter ξ Z c
  have he : ∃ T : letI := W.coaction
        TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A₀) V X.V ≃ₗ[ℂ] TauCeti.Comodule.Hom ℂ B V W.V,
      ∀ f v, T f v = N.parameterEvaluation P.preservesBracket ξ Z (f v) :=
    ⟨LinearEquiv.ofBijective E hE,fun _ _ ↦ rfl⟩
  rw [N.parameterFibre_coaction_eq ξ Z hξ] at he
  obtain ⟨T,hT⟩ := he
  exact ⟨T.trans (restrictionHomEquiv κ hκ d Z.coaction),hT⟩

end ClassicalFPP.CartanPair
