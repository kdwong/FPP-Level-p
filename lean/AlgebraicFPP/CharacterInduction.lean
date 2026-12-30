import AlgebraicFPP.CharacterBlockLift
import AlgebraicFPP.CharacterReciprocity
import ClassicalFPP.OrdinaryLineCharacter
import ClassicalFPP.OrdinaryLineSeparation

/-! Frobenius reciprocity at a normalized compact character vector of ordinary induction. -/
noncomputable section
open Representation CategoryTheory Langlands.HarishChandra Langlands.RealCoveringGroups
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule WithConv TauCeti.Comodule Langlands.LinearAlgebraicGroups
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation] {X : HC.{0} R.pair}

namespace CharacterCoefficient
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing l] [LieAlgebra ℂ l] {L : GKCoordinates B l} [L.Presentation]
  (N : OrdinaryInduction.NormalizedData P L)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint) (Z : Representations.{0} L)
  (b : Z.V ≃ₗ[ℂ] ℂ) (χ : PairCharacter N.parabolicData.parabolicPair)
local notation "Q" => N.parabolicData.parabolic
local notation "S" => CategoryTheory.Functor.obj (N.parameterFunctor χ hP) Z
local notation "ev" => N.parameterEvaluation hP χ Z
variable (hS : ((N.parameterFunctor χ hP).obj Z).IsHarishChandra)

variable {M : Subgroup R.K}
  (hχ : (χ.value : B) = 1)
  {ι : Type} (p : ι → B →ₐ[ℂ] ℂ) (hp : SeparatingPointFamily p)
  (m : ι → R.K) (hm : ∀ i, m i ∈ M)
  (hr : ∀ i, R.point (m i) = (p i).comp N.parabolicData.compact.coordinate.toAlgHom)

include hχ hp hm hr in
/-- The compact Levi action is determined by the normalized section,
including its action on the group of components. -/
theorem inducing_evaluation
    (honto : ∀ k ∈ M, ∃ i, m i = k)
    (hspan : (Q).toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (F : CharacterCoefficient R (⟨(S),Iff.mpr (GK.isHC_iff (S)) hS⟩ : HC.{0} R.pair))
    (he : ∀ v, F.value v = b ((ev) v)) (U : HC.{0} R.pair) :
    F.InducingEvaluation M (Q) (N.lineExponent Z b χ) U := by
  have hv : b ((ev) F.vector) = 1 := (he _).symm.trans F.normalized
  have hz (i : ι) (w : Z.V) :
      b (atPoint (p i) Z.coaction w) = F.character (m i) * b w :=
    N.fibre_compact_character hP Z b χ hχ (p i) (m i) (hr i) F.vector hv _
      (F.eigen (m i)) w
  constructor
  · intro k hk v
    obtain ⟨i,rfl⟩ := honto k hk
    rw [he,he]
    exact N.evaluate_line_character hP Z b χ hχ (p i) (m i) (hr i)
      F.vector hv _ (F.eigen _) v
  · intro T v
    rw [he,he]
    exact N.parameter_line hP Z b χ T v
  · intro v w hw
    apply N.line_separates hP Z b χ hspan
    intro k
    exact (he _).symm.trans ((hw k).trans (he _))
  intro φ hc ha
  obtain ⟨f,hf⟩ := lift_evaluation (X := U) N hP Z b χ hS hχ p hp m hm hr
    F.character hz φ hc ha
  exact ⟨f,fun v ↦ (he _).trans (hf v)⟩

end CharacterCoefficient

end ClassicalFPP.ABPTV
