import AlgebraicFPP.SpinOrdinaryAdmissible
import AlgebraicFPP.SpinCompactIdentifications

/-! Compact identifications in a family of ordinary induced modules. -/

noncomputable section
open LieAlgebra Langlands.HarishChandra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionFour SignedOrder
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
  [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Normalized induction with a fixed admissible coefficient, varied by a
character trivial on the compact stabilizer. The linear map on the fibre
allows the different parabolics to use a common space for evaluation. -/
structure OrdinaryVariation (P : CartanPair A g) [P.pairCoordinates.Presentation]
    (E : Type) [AddCommGroup E] [Module ℂ E] where
  B : Type
  [ring : CommRing B]
  [hopf : HopfAlgebra ℂ B]
  l : Type
  [lie : LieRing l]
  [alg : LieAlgebra ℂ l]
  M : GKCoordinates B l
  [presentation : M.Presentation]
  N : OrdinaryInduction.NormalizedData P.pairCoordinates M
  reciprocity : P.AllParameterEvaluations M N
  Z : Representations.{0} M
  admissible : FiniteTypeMultiplicities Z.coaction
  χ : Ray → PairCharacter N.parabolicData.parabolicPair
  trivial : ∀ t, ((χ t).value : B) = 1
  fibre : Z.V →ₗ[ℂ] E

namespace OrdinaryVariation

attribute [instance] ring hopf lie alg presentation

variable (D : OrdinaryVariation P E)

def member (t : Ray) : Representations.{0} P.pairCoordinates :=
  P.ordinaryMember D.M D.N (D.χ t) D.Z

def evaluate (t : Ray) : (D.member t).V →ₗ[ℂ] E :=
  D.fibre.comp (D.N.parameterEvaluation P.preservesBracket (D.χ t) D.Z)

theorem finite (t : Ray) : FiniteTypeMultiplicities (D.member t).coaction :=
  P.ordinaryMember_admissible D.M D.N (D.χ t) D.Z D.reciprocity
    (D.trivial t) D.admissible

theorem equiv (t : Ray) :
    letI := (D.member t).coaction
    letI := (D.member origin).coaction
    ∃ j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (D.member t).V (D.member origin).V,
      Function.Bijective j ∧ ∀ v, D.evaluate origin (j v) = D.evaluate t v := by
  obtain ⟨j,hj,he⟩ := P.parameter_compact_equiv D.M D.N (D.χ t) (D.χ origin)
    D.reciprocity (D.trivial t) (D.trivial origin) D.Z
  exact ⟨j,hj,fun v ↦ congrArg D.fibre (he v)⟩

variable {c : ℕ} (V : Grade c → OrdinaryVariation P E)

def identifications : CompactIdentifications
    (S := fun t a ↦ (V a).member t) (fun t a ↦ (V a).evaluate t) where
  j t a := ((V a).equiv t).choose
  bijective t a := ((V a).equiv t).choose_spec.1
  preserves t a := ((V a).equiv t).choose_spec.2

end OrdinaryVariation
end ClassicalFPP.SectionSeven
