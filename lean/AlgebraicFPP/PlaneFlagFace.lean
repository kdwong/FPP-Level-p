import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneFlags
import AlgebraicFPP.PlaneFlagRefinement
import ClassicalFPP.UnitaryPairDecomposition

/-! Tempered induction on the face with all zero exponents held fixed. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

open ClassicalFPP.SectionSeven.Orientation
variable {C q : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing q] [LieAlgebra ℂ q]
    [FiniteDimensional ℂ q] {Q : GKCoordinates C q} [hq : Q.Presentation]
    {G : PlaneFlags P M U r} {a d : Grade r}
    {O : NormalizedData P.pairCoordinates Q} {I : NormalizedData Q M}
    (R : FlagRefinement (G.flag a) O I)
    (hc : EnvelopingCoaction.PreservesBracket Q.adjoint)
    (χ : Ray → PairCharacter O.parabolicData.parabolicPair)
    (hχ : ∀ t, (χ t).value.val = 1)
    (he : ∀ t x, (χ t).differential (R.inc x) = (G.character ν ξ a t).differential x)

namespace FlagRefinement
local notation "J" => (I.parameterFunctor (zeroTwist I) hc).obj Z

variable (hf : FiniteDimensional ℂ
      ((I.parameterFunctor (zeroTwist I) hc).obj Z ⟶ (I.parameterFunctor (zeroTwist I) hc).obj Z))
    (hs : ∀ {V : Representations.{0} Q} (f : V ⟶ (I.parameterFunctor (zeroTwist I) hc).obj Z),
      Function.Injective (linearMap f) → ∃ p : (I.parameterFunctor (zeroTwist I) hc).obj Z ⟶ V,
        f ≫ p = 𝟙 V)

include hχ he in
theorem evaluate (t : Ray) :
    O.StagedEvaluation I P.preservesBracket hc (χ t) (zeroTwist I) Z (G.flag a)
      (G.character ν ξ a t) :=
  R.induction P.preservesBracket hc Z _ _ ((G.split a).compact_trivial (ν + (t.val : ℂ) • ξ)) (hχ t) (he t)

def tempered : TemperedStage (P := P) (fun t ↦ G.member Z ν ξ t a) (fun t ↦ G.eval Z ν ξ t a) where
  B := C
  l := q
  M := Q
  N := O
  χ := χ
  trivial := hχ
  Z := J
  tempered := by
    intro n v
    exact ⟨J,𝟙 _,𝟙 _,Category.id_comp _,finite_sum_of_retractions hf hs,fun _ ↦ rfl⟩
  eval := I.parameterEvaluation hc (zeroTwist I) Z
  separates := by
    intro V _ _ c
    exact SectionFive.normalizedEvaluation_compact_injective I hc (zeroTwist I) Z R.inner.1 c
  stages := fun t ↦ Classical.choose (evaluate Z ν ξ R hc χ hχ he t)
  evaluation := fun t ↦ Classical.choose_spec (evaluate Z ν ξ R hc χ hχ he t)

local notation "N" => tempered Z ν ξ R hc χ hχ he hf hs

theorem meets : (N).N.MeetsCompact := R.outer

/-- Replacing the order of the positive planes leaves the inner induction
and its evaluation unchanged. -/
def sorted {O' : NormalizedData P.pairCoordinates Q}
    (R' : FlagRefinement (G.flag d) O' I)
    (hu : O'.parabolicData.compact.coordinate = O.parabolicData.compact.coordinate)
    (t : Ray) (ψ : PairCharacter O'.parabolicData.parabolicPair) (hψ : ψ.value.val = 1)
    (h : ∀ x, ψ.differential (R'.inc x) = (G.character ν ξ d t).differential x) :
    (N).OtherOrder (G.member Z ν ξ t d) where
  data := O'
  χ := ψ
  trivial := hψ
  compact := hu
  meets := R'.outer
  e := Classical.choose (R'.induction P.preservesBracket hc Z (G.character ν ξ d t) ψ
    ((G.split d).compact_trivial (ν + (t.val : ℂ) • ξ)) hψ h)

#print axioms tempered
#print axioms sorted
end FlagRefinement
end ClassicalFPP.SectionSeven
