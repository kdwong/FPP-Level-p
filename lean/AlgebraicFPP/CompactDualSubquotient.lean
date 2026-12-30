import AlgebraicFPP.CartanTwistedSimple
import AlgebraicFPP.CompactDualType
import ClassicalFPP.PairHermitianMultiplicity
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.CompactHeckeIntegral

/-! Subquotients and the duality defined by the compact real form. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open ClassicalFPP.Representations ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.ABPTV

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] {P : CartanPair A₀ g₀} [R : P.pairCoordinates.Presentation]

open ClassicalFPP.SectionSeven
open CompactHecke

local notation "θ" => complexificationLieEquiv P.theta
set_option quotPrecheck false
local notation "𝒞" => Representations.{0} P.pairCoordinates

/-- Precompose the infinitesimal actions by the Cartan involution,
leaving the underlying linear map unchanged. -/
def twistedMap (h : CartanEquivariant P) {X Y : 𝒞} (i : X ⟶ Y) :
    twisted h X ⟶ twisted h Y :=
  let f := linearMap i
  ofMap (X := twisted h X) (Y := twisted h Y) f
    ⟨fun x ↦ (morphism_intertwines i).1 ((θ) x), by
      rw [twisted_coact, twisted_coact]
      exact (morphism_intertwines i).2⟩

variable (hr : P.AdjointDefinedOverReal) (h : CartanEquivariant P)

/-- The Hermitian dual with respect to the compact real form is the
Cartan twist of the restricted Hermitian dual. -/
abbrev compactRealFormDual (X : 𝒞) : 𝒞 :=
  twisted h (restrictedHermitianDual X (P.pairCoordinatesConjugation hr)
    R.separates P.preservesBracket)

/-- The dual of a subquotient is a subquotient of the dual. -/
theorem compactRealFormDual_subquotient {X Y : 𝒞}
    (hX : Representations.IsSubquotient X Y) :
    Representations.IsSubquotient (compactRealFormDual hr h X) (compactRealFormDual hr h Y) := by
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition R.separates R.linearReductivity
  let := E.decidable
  let l := CompactHecke.localUnit E.summand E.internal (Singleton.singleton E.trivial)
  have hl := integralAtTrivial_left E.summand E.internal E.trivial E.trivial_eq
  have h₁ := integralAtTrivial_one E.summand E.internal E.trivial E.trivial_eq
  obtain ⟨S, i, q, hi, hq⟩ := restrictedHermitianDual_isPairSubquotient
    (P.pairCoordinatesConjugation hr) R.separates P.preservesBracket l hl h₁ hX
  exact ⟨twisted h S, twistedMap h i, twistedMap h q, hi, hq⟩

/-- The compact types of an arbitrary module occur in its compact dual. -/
theorem compactType_occurs_in_compactDual (K : CompactRealization A₀)
    (X : 𝒞) (δ : CompactType A₀) (ho : δ.Occurs X.coaction) :
    δ.Occurs (compactRealFormDual hr h X).coaction := by
  unfold compactRealFormDual twisted
  rw [inflate_coaction]
  exact compactType_occurs_in_hermitianDual X hr K δ ho

end ClassicalFPP.ABPTV
