import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedMultiplicity
import ClassicalFPP.CompactMultiplicityOneSubquotients
import AlgebraicFPP.DeformationConstituentChoice
import AlgebraicFPP.CompactRealization

noncomputable section
open Langlands.HarishChandra
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)


open CategoryTheory ABPTV SectionFour

/-- For an inducing character with trivial compact restriction, two simple
subquotients containing the prescribed oriented column are isomorphic. -/
theorem oriented_unique (K : CompactRealization A)
    (χ : PairCharacter N.parabolicData.parabolicPair) (hc : (χ.value : B) = 1)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.k.toSubmodule = ⊤)
    {R : IntegralDatum} {z : ℂ} (δ : CompactType A)
    (F : R.OrientedFibre (pointRepresentation (B := B) (V := Z.V) Z.coaction))
    (W : IntegralDatum.HarmonicColumns F (inducingType N δ) z)
    (hf : 0 < R.f)
    {X Y : Representations.{0} P.pairCoordinates} (hx : X.IsIrreducible) (hy : Y.IsIrreducible)
    (hs : Representations.IsSubquotient X ((N.parameterFunctor χ P.preservesBracket).obj Z))
    (ht : Representations.IsSubquotient Y ((N.parameterFunctor χ P.preservesBracket).obj Z))
    (ho : δ.Occurs X.coaction) (hp : δ.Occurs Y.coaction) :
    Nonempty (X ≅ Y) := by
  letI : MeasurableSpace K.K := borel K.K
  letI : BorelSpace K.K := ⟨rfl⟩
  letI := δ.action
  letI := ((N.parameterFunctor χ P.preservesBracket).obj Z).coaction
  have hm := oriented_multiplicity_one N Z K.complexPoints χ δ
    K.separating hspan hc F W hf (occurs_in_source K.complexPoints K.separating K.regular δ hs ho)
  exact Representations.nonempty_iso_of_irreducible_subquotients_of_compact_multiplicity_one
    ρP.separates ρP.linearReductivity hx hy hs ht δ.action δ.simple.2 ho hp
    ((restrictionHomEquiv K.complexPoints K.separating δ.action
      ((N.parameterFunctor χ P.preservesBracket).obj Z).coaction).finrank_eq.trans hm)

end ClassicalFPP.SectionSix
