import AlgebraicFPP.AngularOperatorGraph
import AlgebraicFPP.AngularReciprocity

/-! Frobenius reciprocity in terms of the graph of the normalized parabolic action. -/

noncomputable section
open CategoryTheory Module
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option autoImplicit false
set_option maxRecDepth 3900
set_option maxHeartbeats 760000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.NormalizedData
open Angular

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B g l : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {P : GKCoordinates A g} [P.Presentation] {L : GKCoordinates B l} [L.Presentation]
    (N : NormalizedData P L) (χ : PairCharacter N.parabolicData.parabolicPair)
    (Z : Representations.{0} L)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "Fibre" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "q" => N.parabolicData.parabolic
local notation "r" => N.parabolicData.compact.coordinate.toCoalgHom.toLinearMap
local notation "u" => N.parabolicData.compact.coordinate.toAlgHom
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "ev" => N.parameterEvaluation hP χ Z

/-- The normalized graph includes the differential of the inducing
module, the half density and the split parameter. -/
def operatorGraph : Set (g × End ℂ Z.V) :=
  Set.range fun Y : q ↦ (Y.val, (Fibre).action Y)

theorem mem_operatorGraph (Y : q) :
    (Y.val, Z.action (N.parabolicData.projection Y) +
      (N.halfDensity.differential Y + χ.differential Y) • (LinearMap.id : End ℂ Z.V)) ∈
      N.operatorGraph χ Z := by
  refine ⟨Y, Prod.ext rfl ?_⟩
  apply LinearMap.ext
  intro v
  exact N.parameterFibre_action χ Z Y v

theorem parameterFibre_iff_graph (hχ : (χ.value : B) = 1) (hB : AlgebraicPointsSeparate B)
    (X : Representations.{0} P) (e : X.V →ₗ[ℂ] Z.V) :
    Representations.IntertwinesRestriction (q).incl (r) X (Fibre) e ↔
      GraphEquations P (u) Z.coaction (N.operatorGraph χ Z) X e := by
  have hco : (Fibre).coact = Z.coact :=
    congrArg (fun c : TauCeti.Comodule ℂ B Z.V ↦ c.coact) (N.parameterFibre_coaction_eq χ Z hχ)
  unfold Representations.IntertwinesRestriction GraphEquations
  rw [compact_iff (u) Z.coaction hB X e, hco, and_comm]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro h _ ⟨Y,rfl⟩ v
    exact h Y v
  · intro h Y v
    exact h _ ⟨Y,rfl⟩ v

theorem represents_graph (hχ : (χ.value : B) = 1) (hB : AlgebraicPointsSeparate B) :
    Represents (GraphEquations P (u) Z.coaction (N.operatorGraph χ Z)) (S) (ev) := by
  have he := N.parameterFibre_iff_graph χ Z hχ hB
  exact ⟨(he _ _).mp (N.parameterEvaluation_intertwinesRestriction hP χ Z),
    fun X e he' ↦ N.parameterEvaluation_existsUnique_lift hP χ Z X e ((he _ _).mpr he')⟩

end ClassicalFPP.OrdinaryInduction.NormalizedData
