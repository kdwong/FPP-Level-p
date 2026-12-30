import AlgebraicFPP.Symplectic.ParameterFamilyDetection

/-! Detection by evaluation on a compact type, for a fixed pair
of indexing sets for the inducing coefficient and the continuous character. -/
noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

open TauCeti.Comodule

variable {I J : Type u} (χ : I → J → PairCharacter N.parabolicData.parabolicPair)
    (Z : I → Representations.{u} M)

def DetectsAt {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)
    (i : I) (D : (U →ₗ[ℂ] (Z i).V) → Prop) : Prop :=
  ∀ j : J,
    letI := c
    let S := P.ordinaryMember M N (χ i j) (Z i)
    letI := S.coaction
    ∀ f : Hom ℂ (ℂ ⊗[ℝ] A₀) U S.V, f ≠ 0 →
      D ((N.parameterEvaluation P.preservesBracket (χ i j) (Z i)).comp f.toLinearMap)

def DetectsFamily (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B) : Prop :=
  ∀ {U : Type u} [AddCommGroup U] [Module ℂ U]
    (c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) U)
    (i : I) (D : (U →ₗ[ℂ] (Z i).V) → Prop),
    (letI := corestrictRationalComodule r.toCoalgHom c
     letI := (Z i).coaction
     ∀ f : Hom ℂ B U (Z i).V, f ≠ 0 → D f.toLinearMap) →
    P.DetectsAt M N χ Z c i D

theorem detectsFamily_of_reciprocity (r : (ℂ ⊗[ℝ] A₀) →ₐc[ℂ] B)
    (hr : N.parabolicData.compact.coordinate = r) (hb : P.AllParameterEvaluations M N)
    (hχ : ∀ i j, ((χ i j).value : B) = 1) :
    P.DetectsFamily M N χ Z r :=
  by
    intro U hU mU c i D hd
    exact P.family_detection M N r hr hb χ hχ Z c i D hd

end ClassicalFPP.CartanPair
