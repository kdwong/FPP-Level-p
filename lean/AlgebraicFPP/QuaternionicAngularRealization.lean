import AlgebraicFPP.QuaternionicSelected
import AlgebraicFPP.AngularRealization

/-! Realization of the quaternionic spectral lists at the parameter
attached to the chosen lowest compact type. -/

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

/-- The angular classification is used only to match the two columns of
the selected parameter. The central and proper cases then give the same
realization statement. -/
theorem angular_realized
    (hχ : HasInfinitesimalCharacter X.obj.lieAction η.centralCharacter)
    (hmatch : letI := ambientPresentation P ha
      C.matching μ (C.selectedParameter hD hm ha K hP hk X hX hτ hν η (ABPTV.theorem23 P))) :
    ∃ u, ∃ hu : SymmetricExponents μ u,
      ∃ F : Angular P C.fullCartan (quaternionicLists hu).data, Angular.Realized D ha X F := by
  classical
  letI := ambientPresentation P ha
  have hc := C.selectedParameter_character hD hm ha K hP hk X hX hτ hν η (ABPTV.theorem23 P) hχ
  obtain ⟨u,hu,F,hg,he⟩ := C.angular_of_matching hD _ η hc hmatch
  refine ⟨u,hu,F,?_⟩
  by_cases hpos : μ ≠ 0
  · rw [selectedParameter,dif_pos hpos] at he
    let Q := C.parabolic hD hm hpos
    letI := restrictedPresentation Q (K.reductiveLevis hP Q)
    let T := (C.chambers hD hm hpos).bottom hD hk hP
    let I := C.bottomInput hD hm hpos T hX hτ hν
    exact Angular.Realized.proper T hg ⟨I,he⟩
  · rw [selectedParameter,dif_neg hpos] at he
    exact Angular.Realized.central ((grading_flat μ).mpr (not_not.mp hpos)) (by rw [he]; exact hχ)

end Matrices
end TypeC
end ClassicalFPP.SectionNine
