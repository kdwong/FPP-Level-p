import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneDiagonalInduction

/-! The full linear induction used in the exceptional orthogonal case. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]


namespace ParityTensor
open PlaneCartan
open ClassicalFPP.SectionSeven.Orientation SectionFour.RealPlane HopfAlgebra

/-- A full tensor of discrete planes in a linear Levi. The three final fields
record the full linear classification and the tempered commutant hypotheses.
They concern neither a determinant subgroup nor a spin group. -/
structure LinearInduction {n : ℕ} (k : Fin n → ℕ) (blocks : Fin n → ℝ) (N : NormalizedData P M)
    (Z : Representations.{0} M) (φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ)
    (ψ : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) →* ℤˣ) where
  meets : N.MeetsCompact
  onto : Function.Surjective N.parabolicData.compact.coordinate
  r : WithConv (B →ₐ[ℂ] ℂ)
  odd : Reflection φ r
  pr : Fin n → m →ₗ⁅ℂ⁆ planeLie
  c : Fin n → planeOrthogonalCoordinateAlgebra →ₐc[ℂ] B
  χ : GroupLike ℂ B
  basis : DiscretePlaneTensorRealization Z k pr c χ
  det : GroupLike ℂ (ℂ ⊗[ℝ] A)
  square : det.val ^ 2 = 1
  small : ∀ a : WithConv (B →ₐ[ℂ] ℂ), detProduct c a.ofConv = signValue (φ a)
  large : ∀ a : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ), a.ofConv det.val = signValue (ψ a)
  restrict : N.parabolicData.compact.coordinate det.val = ∏ i, c i planeOrthogonalGenericMatrix.det
  simple : Z.IsIrreducible
  adm : FiniteTypeMultiplicities Z.coaction
  classification : DiscreteParameter blocks (angular k) →
      QuotientAndLowest ((N.functor hP.preservesBracket).obj Z)
  finite : FiniteDimensional ℂ ((N.functor hP.preservesBracket).obj Z ⟶
      (N.functor hP.preservesBracket).obj Z)
  splitOff : ∀ {T : Representations.{0} P} (e : T ⟶ (N.functor hP.preservesBracket).obj Z),
      Function.Injective (linearMap e) → ∃ p : (N.functor hP.preservesBracket).obj Z ⟶ T, e ≫ p = 𝟙 T

variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [hL : L.Presentation] {Q : GKCoordinates E y} [hQ : Q.Presentation]
    {N : NormalizedData P M} {F : NormalizedData Q L} {Z : Representations.{0} M}
    {φ : WithConv (B →ₐ[ℂ] ℂ) →* ℤˣ}
    {ψ : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) →* ℤˣ}
    {n : ℕ} {k : Fin n → ℕ} {blocks : Fin n → ℝ}
    (G₀ : LinearInduction k blocks N Z φ ψ)

include G₀ in
theorem LinearInduction.stage (hpos : ∀ i, 2 ≤ k i)
    (D₀ : DiagonalStage N F φ ψ) (X : Representations.{0} L)
    (U₀ : D₀.Coefficient Z X)
    (hF : F.MeetsCompact)
    (ho : Function.Surjective F.parabolicData.compact.coordinate)
    (hs : Function.Surjective F.parabolicData.projection)
    (hX : X.IsIrreducible) :
    ((F.parameterFunctor (zeroTwist F) hQ.preservesBracket).obj X).IsIrreducible :=
  diagonal_induction N F hP.preservesBracket hQ.preservesBracket Z X G₀.meets hF D₀ U₀ G₀.odd
    G₀.onto ho hs G₀.basis G₀.det G₀.square G₀.small G₀.large G₀.restrict hpos G₀.simple G₀.adm
    blocks G₀.classification G₀.finite G₀.splitOff hX

#print axioms LinearInduction.stage
end ParityTensor
end ClassicalFPP.SectionSeven
