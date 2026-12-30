import AlgebraicFPP.AngularPartialOrder
import AlgebraicFPP.AngularReciprocity
import AlgebraicFPP.GenericOrdinaryParameters
import AlgebraicFPP.SplitAffineAction

/-! Change of order of two ordinary inductions with the same Levi
and the same split parameter. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4600
set_option maxHeartbeats 845000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular



attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N N₁ : NormalizedData P.pairCoordinates L)
  (Z : Representations.{0} L)

local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap

local notation "u" => N.parabolicData.compact.coordinate.toAlgHom

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (S₁ : SplitData N₁ a) (C : PositiveCartan (ℂ ⊗[ℝ] g₀))
  (v : Module.Dual ℂ a →ₗ[ℂ] Module.Dual ℂ C.h)
  (A : Finset (Angular.Pos C)) (U : C.h)

local notation "I" μ:max => ((N.parameterFunctor (S.character μ) P.preservesBracket).obj Z)
local notation "I₁" μ:max => ((N₁.parameterFunctor (S₁.character μ) P.preservesBracket).obj Z)
local notation "q₁" => N₁.parabolicData.parabolic
local notation "u₁" => N₁.parabolicData.compact.coordinate.toAlgHom
open ClassicalFPP.SectionThree ClassicalFPP.ABPTV

/-- Moving exactly the roots of the given inversion set yields
an isomorphism away from a countable family of root hyperplanes. -/
theorem generic_change_of_chamber
    (hZ : ∀ X z, Z.action X z = 0) (hB : AlgebraicPointsSeparate B) (hr : (u₁) = (u))
    (hu : ∀ i, 0 < (signed C A i U).re)
    (hg : Crossable C P.pairCoordinates (u) (θ) v A)
    (hc : ∀ μ, ParabolicCharacter C C.positiveElement (q).incl
      (N.inducingScalar (S.character μ)) (v μ + C.rho))
    (hd : ∀ μ, ParabolicCharacter C U (q₁).incl
      (N₁.inducingScalar (S₁.character μ)) (v μ + half C A)) :
    Generic (fun μ ↦ Nonempty ((I μ) ≅ (I₁ μ))) := by
  apply (partial_chamber C P.pairCoordinates (u) Z.coaction v A U hu hg).mono
  intro μ he
  have hp := N.represents_chamber (S.character μ) Z C C.positiveElement (v μ + C.rho)
    (S.compact_trivial μ) hZ hB (hc μ)
  have hn := N₁.represents_chamber (S₁.character μ) Z C U (v μ + half C A)
    (S₁.compact_trivial μ) hZ hB (hd μ)
  rw [hr] at hn
  exact he.iso hp hn

/-- At a singular parameter the same construction provides the
two affine motions required by Theorem 3.12. -/
theorem genericOrder_of_chamber
    (hZ : ∀ X z, Z.action X z = 0) (hB : AlgebraicPointsSeparate B) (hr : (u₁) = (u))
    (hu : ∀ i, 0 < (signed C A i U).re)
    (hg : Crossable C P.pairCoordinates (u) (θ) v A)
    (hc : ∀ μ, ParabolicCharacter C C.positiveElement (q).incl
      (N.inducingScalar (S.character μ)) (v μ + C.rho))
    (hd : ∀ μ, ParabolicCharacter C U (q₁).incl
      (N₁.inducingScalar (S₁.character μ)) (v μ + half C A))
    (K : CompactRealization A₀)
    (hs : (q).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hi : ∀ X : q, X.val ∈ P.k → X ∈ N.parabolicData.parabolicPair.inclusion.range)
    (hs₁ : (q₁).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (hi₁ : ∀ X : q₁, X.val ∈ P.k → X ∈ N₁.parabolicData.parabolicPair.inclusion.range)
    (ν : Module.Dual ℂ a) : GenericOrder (I ν) (I₁ ν) :=
  GenericOrder.of_generic_isomorphism (fun z ↦ I z) (fun z ↦ I₁ z) ν
    (N.split_affine_motion Z K S ν hs hi)
    (N₁.split_affine_motion Z K S₁ ν hs₁ hi₁)
    (N.generic_change_of_chamber N₁ Z S S₁ C v A U hZ hB hr hu hg hc hd)

end ClassicalFPP.OrdinaryInduction.NormalizedData
