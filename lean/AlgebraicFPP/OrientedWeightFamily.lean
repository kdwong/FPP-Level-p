import SharedGK.Modules.Basic
import AlgebraicFPP.OrientedRealDirections
import AlgebraicFPP.OrientedEigenfunctional
import ClassicalFPP.SectionSixDefiningActions
import AlgebraicFPP.OrientedOrdinarySeries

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

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)

open ABPTV SectionFour

namespace IntegralDatum

variable {R : IntegralDatum} {I : Finset (Fin R.f)}
    (E : R.SplitCoordinates a) (K : CompactRealization A)


local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "initial" => R.parameterAt E R.x

variable [PreconnectedSpace K.K]

/-- One extremal functional for the original inducing representation
supplies the weights for all motions of the real lines simultaneously. -/
theorem weights_of_initial_functional
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (hZ : Z.IsIrreducible)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (C : PositiveCartan 𝔤) (hh : C.h ≤ p)
    (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (ht : ∀ i, D.vector i ∈ C.h)
    (η : Module.Dual ℂ C.h) (f : Module.Dual ℂ Z.V) (hf : f ≠ 0)
    (he : ∀ x : C.h, ∀ v,
      f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hh x)) v) = η x * f v)
    (hz : ∀ x : positiveRootSubalgebra C.h C.positiveElement, ∀ v,
      f (Z.action (N.parabolicData.projection (LieSubalgebra.inclusion hn x)) v) = 0)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hr : C.HasRealInfinitesimalCharacter Y.action)
    (hsub : Representations.IsSubquotient Y ((N.parameterFunctor (S.character (initial)) P.preservesBracket).obj Z)) :
    Nonempty (∀ J : Finset (Fin R.f),
      InducingWeight N Z S (initial) (R.lineDirection E J)) := by
  refine ⟨fun J ↦ Classical.choice ?_⟩
  exact InducingWeight.of_initial_functional N Z K.complexPoints S (initial)
    (R.lineDirection E J) K.separating K.regular hZ hproj hspan C hh hn
    (D.direction_mem_rootSpan C hh G.vector_ne_zero ht J) η f hf he hz hY hr hsub

/-- For an inducing line the eigenfunctional and all its positive
root identities follow from the dimension. -/
theorem weights_of_initial_line
    (D : SplitAxes N S E)
    (G : DefiningActions (R := R) K.complexPoints D.vector P)
    (hZ : Module.finrank ℂ Z.V = 1)
    (hproj : Function.Surjective N.parabolicData.projection)
    (hspan : (p).toSubmodule ⊔ P.k.toSubmodule = ⊤)
    (C : PositiveCartan 𝔤) (hh : C.h ≤ p)
    (hn : positiveRootSubalgebra C.h C.positiveElement ≤ p)
    (ht : ∀ i, D.vector i ∈ C.h)
    {Y : Representations.{0} P.pairCoordinates} (hY : Y.IsIrreducible)
    (hr : C.HasRealInfinitesimalCharacter Y.action)
    (hsub : Representations.IsSubquotient Y ((N.parameterFunctor (S.character (initial)) P.preservesBracket).obj Z)) :
    Nonempty (∀ J : Finset (Fin R.f),
      InducingWeight N Z S (initial) (R.lineDirection E J)) := by
  refine ⟨fun J ↦ Classical.choice ?_⟩
  apply InducingWeight.of_initial_line N Z K.complexPoints S (initial)
    (R.lineDirection E J) K.separating K.regular hZ hproj hspan C hh hn
    (D.direction_mem_rootSpan C hh G.vector_ne_zero ht J) hY hr
  simpa only [ordinaryRay,splitLine,Complex.ofReal_zero,zero_smul,add_zero] using hsub

end IntegralDatum
end ClassicalFPP.SectionSix
