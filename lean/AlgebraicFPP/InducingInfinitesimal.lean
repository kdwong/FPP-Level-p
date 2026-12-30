import AlgebraicFPP.SeparatingCartan
import AlgebraicFPP.ConnectedCentralOperators
import AlgebraicFPP.CharacterReciprocity

/-! Evaluation of the infinitesimal character of ordinary induction from a line. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra InnerConjugacy RationalComodule
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [IsKilling ℂ g]
  [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A)]
  {P : GKCoordinates A g} {R : P.Presentation} {Y : HC.{0} R.pair}
  {G : CharacterCoefficient R Y} {M : Subgroup R.K} {q : LieSubalgebra ℂ g}
  {α : q → ℂ} {X : HC.{0} R.pair}
  (C : PositiveCartan g) (ξ₀ : Module.Dual ℂ C.h)
local notation "n₀" => positiveRootSubalgebra C.h C.positiveElement

theorem CharacterCoefficient.InducingEvaluation.infinitesimal_character
    (H : G.InducingEvaluation M q α X)
    (hK : ∀ a : A, a * a = a → a = 0 ∨ a = 1)
    (e : g ≃ₗ⁅ℂ⁆ g) (he : FixesCenter e)
    (hh : ∀ T : C.h, e T.val ∈ q)
    (hn : ∀ Z : n₀, e Z.val ∈ q)
    (hw : ∀ T : C.h, α ⟨e T.val,hh T⟩ = (ξ₀+C.rho) T)
    (hz : ∀ Z : n₀, α ⟨e Z.val,hn Z⟩ = 0) :
    HasInfinitesimalCharacter Y.obj.lieAction (C.centralCharacter ξ₀) := by
  letI := R
  refine infinitesimal_character_of_inner_cartan Y.obj.lieAction
    (fun k ↦ Y.obj.compactAction k) G.value C ξ₀ e he H.separates
    (compact_central_commute (inCoordinates R Y) hK) ?_ ?_
  · intro T v
    exact (H.differential ⟨e T.val,hh T⟩ v).trans (congrArg (· * G.value v) (hw T))
  intro Z v
  exact (H.differential ⟨e Z.val,hn Z⟩ v).trans (by rw [hz,zero_mul])

end ClassicalFPP.ABPTV
