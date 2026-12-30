import SharedGK.Modules.Basic
import AlgebraicFPP.RegularCartanNegative
import AlgebraicFPP.FundamentalAbelian
import AlgebraicFPP.FundamentalImaginary
import ClassicalFPP.AdaptedPositiveCartan
import ClassicalFPP.GradingParabolic
import AlgebraicFPP.ImaginaryCompact

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.CompactWeightData
open SectionSix CompactFactor
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  (D : CompactWeightData P)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "σ" => complexificationConjugation g
local notation "θ" => complexificationLieEquiv P.theta

variable [Nontrivial (ℂ ⊗[ℝ] g)]

/-- An imaginary regular element of the compact chamber determines
a proper θ-stable Borel with the prescribed compact positive system. -/
theorem exists_fundamental_borel (hD : D.HasKillingNorm) :
    ∃ (Z : 𝔤) (Q : ProperThetaStableParabolic P (compactGradingStabilizer P Z)),
      Q.C.h = D.fundamentalCentralizer ∧ Nonempty (D.CompatibleChambers Q) := by
  letI : IsLieAbelian D.h := ⟨fun X Y ↦ Subtype.ext (D.compact_commute hD X Y)⟩
  letI := D.fundamental_abelian hD
  letI := D.fundamental_cartan hD
  let J := positiveCartanAdaptedTo D.fundamentalCentralizer 0
  obtain ⟨U,hu,hc,hr,hi⟩ := D.fundamental_imaginary J D.fundamental_contains hD rfl
  let C : PositiveCartan (𝔤) :=
    { h := D.fundamentalCentralizer
      positiveElement := D.includeInCartan J D.fundamental_contains U
      regular := hr }
  let Q := properThetaStableParabolicOfGrading P C C.positiveElement
    (imaginary_compact_of_involutions P.theta U.val.val
      (P.complexificationTheta_fixed U.val.property) hu)
    U.val.property hi (fun a ha ↦ ((C.rootBase_isPos_iff a).mp ha).le)
    C.grading_negative D.fundamental_theta
  exact ⟨U.val.val,Q,rfl,⟨⟨D.fundamental_contains,U,hc,
    fun a _ ↦ C.regular a,fun a _ ↦ C.rootBase_isPos_iff a⟩⟩⟩

/-- Cartan data for a proper Borel under the intrinsic compact hypotheses. -/
theorem fundamental_bottom [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A)]
    (hD : D.HasKillingNorm)
    (hK : ∀ x : ℂ ⊗[ℝ] A, x * x = x → x = 0 ∨ x = 1)
    (hP : P.AdjointDefinedOverReal) :
    ∃ (Z : 𝔤) (Q : ProperThetaStableParabolic P (compactGradingStabilizer P Z)),
      Q.C.h = D.fundamentalCentralizer ∧ Nonempty (BottomLayerCartan D Q) := by
  obtain ⟨Z,Q,he,⟨S⟩⟩ := D.exists_fundamental_borel hD
  exact ⟨Z,Q,he,⟨S.bottom hD hK hP⟩⟩

end ClassicalFPP.CompactWeightData
