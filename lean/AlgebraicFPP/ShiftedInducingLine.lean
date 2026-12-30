import AlgebraicFPP.SplitCharacterShift
import AlgebraicFPP.CompactRealization
import ClassicalFPP.SectionSixOrdinaryFrame
import ClassicalFPP.SectionSevenRank
import ClassicalFPP.InducingMultiplicityOne
import ClassicalFPP.RationalComoduleHomModule
import AlgebraicFPP.HCForms

/-! The normalized induction and the compact multiplicity after a scalar shift. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open SectionSix Module Langlands.HarishChandra CategoryTheory

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "r₀" => N.parabolicData.compact.coordinate
variable {c d : ℕ} {I : Finset (Fin c)} {μ : CompactType A}
  {allowed : CompactType A → Prop}

variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : OrdinaryInduction.SplitData N a)
  (ν ξ : Dual ℂ a)
  (J : Ray → HC.{0} ρP.pair)
local notation "ray₀" => ordinaryRay N Z (splitLine N S ν ξ)
local notation "J₀" => fun t ↦ ABPTV.inCoordinates (P := P.pairCoordinates) ρP (J t)

variable (τ : PairCharacter M) (hτ : (τ.value : B) = 1)
  (β : Dual ℂ a)
  (hβ : ∀ U, τ.differential (N.parabolicData.projection U) = -β (S.projection U))

include hτ in
/-- The compact multiplicity is independent of a twist trivial on
the compact stabilizer. -/
theorem inducingMultiplicityOne_of_trivial_compact_twist
    (hm : CartanPair.InducingMultiplicityOne M (r₀) Z μ.action) :
    CartanPair.InducingMultiplicityOne M (r₀) (pairCharacterTwist τ Z) μ.action := by
  let c := corestrictRationalComodule (r₀).toCoalgHom μ.action
  change finrank ℂ (homModule (A := B) (W := Z.V) c (pairCharacterTwist τ Z).coaction) = 1
  rw [NormalizedData.twist_coaction_of_compact_value_one τ Z hτ]
  exact hm

include hτ hβ in
/-- A shift of the coefficient by the negative of β and a shift
of the initial exponent by β give isomorphic modules at every point. -/
theorem ordinaryRay_iso_of_coefficient_shift (t : Ray) :
    Nonempty (((ray₀) t) ≅ ordinaryRay N (pairCharacterTwist τ Z)
      (splitLine N S (ν + β) ξ) t) := by
  refine N.parameterIso_of_shift Z P.preservesBracket (splitLine N S ν ξ t.val)
    (splitLine N S (ν + β) ξ t.val) τ (S.compact_trivial _) (S.compact_trivial _) hτ ?_
  intro U
  simp only [splitLine, S.differential, hβ, LinearMap.add_apply]
  abel

include hτ hβ in
/-- The same selected module occurs in the shifted presentation. -/
theorem ordinaryRay_subquotient_of_coefficient_shift
    (hsub : ∀ t, Representations.IsSubquotient ((J₀) t) ((ray₀) t)) (t : Ray) :
    Representations.IsSubquotient ((J₀) t) (ordinaryRay N (pairCharacterTwist τ Z)
      (splitLine N S (ν + β) ξ) t) := by
  obtain ⟨e⟩ := ordinaryRay_iso_of_coefficient_shift N Z S ν ξ τ hτ β hβ t
  obtain ⟨U, i, q, hi, hq⟩ := hsub t
  refine ⟨U, i ≫ e.hom, q, ?_, hq⟩
  rw [Representations.linearMap_comp]
  exact (Representations.injective_of_mono e.hom).comp hi

end ClassicalFPP.SectionSeven
