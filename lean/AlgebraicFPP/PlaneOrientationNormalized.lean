import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneOrientationInduction
import AlgebraicFPP.Symplectic.TrivialPairCharacter

/-! The determinant involution on a normalized parabolic induction. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSeven
open Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]

namespace Orientation

variable (N : NormalizedData P M)
    (hb : EnvelopingCoaction.PreservesBracket P.adjoint)
    (Z : Representations.{0} M)
    (ν : PairCharacter N.parabolicData.parabolicPair)
local notation "D" => N.parabolicData
local notation "S" => (N.parameterFunctor ν hb).obj Z
local notation "Y" => pairCharacterTwist ν (N.inflationFunctor.obj Z)
local notation "ev" => N.parameterEvaluation hb ν Z

theorem parameter_reciprocal :
    Reciprocal (D).parabolic.incl (D).compact.coordinate (S) (Y) (ev) :=
  ⟨N.parameterEvaluation_intertwinesRestriction hb ν Z,
    N.parameterEvaluation_existsUnique_lift hb ν Z⟩

theorem parameter_sign (hν : ν.value.val = 1)
    {f : (B →ₐ[ℂ] ℂ) → ℂ} {T : End ℂ Z.V} (ht : Signed Z f T) :
    Signed (Y) f T := by
  refine ⟨ht.square,?_,?_⟩
  · intro q v
    have he : (Y).coaction = Z.coaction := N.parameterFibre_coaction_eq ν Z hν
    change T (atPoint q (Y).coaction v) = f q • atPoint q (Y).coaction (T v)
    rw [he]
    exact ht.compact _ _
  intro z v
  change T ((Y).action z v) = (Y).action z (T v)
  rw [N.parameterFibre_action,N.parameterFibre_action,map_add,map_smul,ht.lie]

/-- The construction uses the same sign for every continuous exponent.
Evaluation intertwines the two sign operators. -/
theorem normalized (hν : ν.value.val = 1) (χ : PairCharacter P)
    (hc : ∀ z, χ.differential z = 0) (hs : ∀ k : A →ₐ[ℂ] ℂ, k χ.value.val * k χ.value.val = 1)
    {T : End ℂ Z.V} (ht : Signed Z (fun q ↦ q ((D).compact.coordinate χ.value.val)) T) :
    ∃ U : End ℂ (S).V, Signed (S) (fun k ↦ k χ.value.val) U ∧
      ∀ v, (ev) (U v) = T ((ev) v) :=
  (parameter_reciprocal N hb Z ν).induce χ hc hs (parameter_sign N Z ν hν ht)

abbrev zeroTwist := PairCharacter.trivialOn (D).parabolicPair

def zeroIso :
    (N.parameterFunctor (zeroTwist N) hb).obj Z ≅ (N.functor hb).obj Z :=
  ((RationalCoinduction.lieCoinductionFunctor (D).parabolic (D).ambientPair
    (D).parabolicPair (D).ambient_bracket (D).parabolic_adjoint (D).parabolic_inclusion) ⋙
      Representations.zuckermanFunctor hb (D).compact.coordinate.toCoalgHom.toLinearMap).mapIso
      (PairCharacter.trivialOn_iso (N.inflationFunctor.obj Z))

#print axioms normalized
#print axioms zeroIso
end Orientation
end ClassicalFPP.SectionSeven
