import SharedGK.Modules.Basic
import AlgebraicFPP.QuaternionicChambers
import AlgebraicFPP.QuaternionicBottomLayer
import AlgebraicFPP.QuaternionicMatching
import AlgebraicFPP.ReductiveLevis
import AlgebraicFPP.FineCharacter

/-! The parameter selected by the quaternionic angular grading. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionNine
namespace TypeC
open ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
variable {A₀ g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P}
local notation "𝔤" => ℂ ⊗[ℝ] g₀
open ClassicalFPP.SectionSeven ClassicalFPP.SectionEight Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
local notation "J" => Fin n ⊕ Fin n

namespace Matrices
variable (C : Matrices D n)

variable [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
local notation "θ" => complexificationLieEquiv P.theta
variable (hD : D.HasKillingNorm) {μ : Fin n → ℕ} (hm : Antitone μ)

open CategoryTheory Langlands.HarishChandra ABPTV
variable [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)]
  (ha : IsLinearlyReductive.{0} (ℂ ⊗[ℝ] A₀)) (K : CompactRealization A₀)
  (hP : P.AdjointDefinedOverReal) (hk : ∀ e : ℂ ⊗[ℝ] A₀, e * e = e → e = 0 ∨ e = 1)
  (X : HC.{0} (ambient P ha)) (hX : Simple X) {τ : CompactType A₀}
  (hτ : D.IsLowest (Representations.coaction (P := P.pairCoordinates) (R := ambientPresentation P ha) X.obj) τ)
  (hν : D.IsHighestWeight τ (weight C.q (row μ)))
  (η : C.fullCartan.DominantRealParameter)

variable (h23 : letI := ambientPresentation P ha
    Theorem23Statement P)

/-- On the central grading one keeps the original infinitesimal character.
For a proper grading one takes the shifted character of the inducing module
selected by the prescribed lowest compact type. -/
def selectedParameter : Module.Dual ℂ C.fullCartan.h := by
  classical
  letI := ambientPresentation P ha
  if hpos : μ ≠ 0 then
    let Q := C.parabolic hD hm hpos
    letI := restrictedPresentation Q (K.reductiveLevis hP Q)
    let T := (C.chambers hD hm hpos).bottom hD hk hP
    let I := C.bottomInput hD hm hpos T hX hτ hν
    exact T.fineParameter I h23
  else
    exact η.val.val

theorem selectedParameter_character
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter) :
    C.fullCartan.centralCharacter (C.selectedParameter hD hm ha K hP hk X hX hτ hν η h23) =
      η.centralCharacter := by
  classical
  letI := ambientPresentation P ha
  unfold selectedParameter
  split
  · rename_i hpos
    let Q := C.parabolic hD hm hpos
    letI := restrictedPresentation Q (K.reductiveLevis hP Q)
    let T := (C.chambers hD hm hpos).bottom hD hk hP
    let I := C.bottomInput hD hm hpos T hX hτ hν
    exact T.fine_character_eq I h23 hχ
  · rfl

end Matrices
end TypeC
end ClassicalFPP.SectionNine
