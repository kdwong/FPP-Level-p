import AlgebraicFPP.CartanTwistedSimple
import ClassicalFPP.CartanEigenspaces
import ClassicalFPP.OrdinaryCompactReciprocity

/-! Frobenius reciprocity for ordinary induction twisted by the Cartan involution. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 5200
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData

attribute [local instance 100] LieRing.ofAssociativeRing
open ClassicalFPP.SectionFour

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

local notation "g" => ℂ ⊗[ℝ] g₀
local notation "θ" => complexificationLieEquiv P.theta

variable (h : CartanEquivariant P)

/-- The Cartan involution may be moved from the source to the
target of an intertwining map. -/
theorem cartan_intertwines_iff (X Y : Representations.{0} P.pairCoordinates)
    (f : X.V →ₗ[ℂ] Y.V) :
    (twisted h X).Intertwines Y f ↔ X.Intertwines (twisted h Y) f := by
  constructor
  · intro hf
    refine ⟨fun z v ↦ ?_, ?_⟩
    · have he : f (X.action ((θ) ((θ) z)) v) = Y.action ((θ) z) (f v) :=
        hf.1 ((θ) z) v
      rw [SectionSix.parabolic_complexTheta_involutive (P := P) z] at he
      exact he
    · have he := hf.2
      rw [twisted_coact] at he ⊢
      exact he
  · intro hf
    refine ⟨fun z v ↦ ?_, ?_⟩
    · have he : f (X.action ((θ) z) v) = Y.action ((θ) ((θ) z)) (f v) :=
        hf.1 ((θ) z) v
      rw [SectionSix.parabolic_complexTheta_involutive (P := P) z] at he
      exact he
    · have he := hf.2
      rw [twisted_coact] at he ⊢
      exact he

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
  {L : GKCoordinates B l} [L.Presentation]
  (N : NormalizedData P.pairCoordinates L)
  (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "S" => (N.parameterFunctor χ P.preservesBracket).obj Z
local notation "ev" => N.parameterEvaluation P.preservesBracket χ Z
local notation "j" => (θ).toLieHom.comp (q).incl

/-- On the twisted representation, evaluation intertwines restriction
along the composite of the parabolic inclusion and the Cartan involution. -/
theorem twisted_parameterEvaluation_intertwines :
    Representations.IntertwinesRestriction (j) (r) (twisted h (S)) (Fibre) (ev) := by
  have he := N.parameterEvaluation_intertwinesRestriction P.preservesBracket χ Z
  refine ⟨fun U x ↦ ?_, ?_⟩
  · change (ev) ((S).action ((θ) ((θ) U.val)) x) = (Fibre).action U ((ev) x)
    rw [SectionSix.parabolic_complexTheta_involutive (P := P) U.val]
    exact he.1 U x
  · rw [twisted_coact]
    exact he.2

/-- Every parabolic intertwiner for the conjugate inclusion lifts
uniquely to a morphism into the twisted ordinary induced module. -/
theorem twisted_parameterEvaluation_existsUnique_lift
    (X : Representations.{0} P.pairCoordinates) (f : X.V →ₗ[ℂ] (Fibre).V)
    (hf : Representations.IntertwinesRestriction (j) (r) X (Fibre) f) :
    ∃! F : X.V →ₗ[ℂ] (S).V, X.Intertwines (twisted h (S)) F ∧ (ev).comp F = f := by
  have h' : Representations.IntertwinesRestriction (q).incl (r) (twisted h X) (Fibre) f := by
    refine ⟨hf.1, ?_⟩
    rw [twisted_coact]
    exact hf.2
  obtain ⟨F, ⟨hF, he⟩, hu⟩ :=
    N.parameterEvaluation_existsUnique_lift P.preservesBracket χ Z (twisted h X) f h'
  refine ⟨F, ⟨(cartan_intertwines_iff h X (S) F).mp hF, he⟩, ?_⟩
  rintro G ⟨hG, hg⟩
  exact hu G ⟨(cartan_intertwines_iff h X (S) G).mpr hG, hg⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
