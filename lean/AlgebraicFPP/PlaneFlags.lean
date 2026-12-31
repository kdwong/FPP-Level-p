import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRowsApplication
import AlgebraicFPP.PlaneCompactChange
import AlgebraicFPP.SpinTemperedStage
import AlgebraicFPP.SpinOrdinaryVariation
import AlgebraicFPP.PlaneOrderedStage

/-! All chamber inductions from one admissible discrete coefficient.
The split parameter is allowed to vary through its singular values. -/
noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 145000

namespace ClassicalFPP.SectionSeven
open SectionSix
open SectionFive (prefixSum)
open Representation Langlands.HarishChandra CategoryTheory OrdinaryInduction RationalComodule
open SectionFour SignedOrder Representations

variable {r : ℕ} {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [ρ : P.pairCoordinates.Presentation]
  {B m : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing m] [LieAlgebra ℂ m]
  {M : GKCoordinates B m} [M.Presentation] (Z : Representations.{0} M)
  {U : Type} [AddCommGroup U] [Module ℂ U] (ν ξ : Dual ℂ U) {μ τ : CompactType A}
  (K : ABPTV.CompactRealization A)


attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700

structure PlaneFlags (P : CartanPair A g) [P.pairCoordinates.Presentation] (M : GKCoordinates B m)
    [M.Presentation] (U : Type) [AddCommGroup U] [Module ℂ U] (r : ℕ) where
  flag : Grade r → NormalizedData P.pairCoordinates M
  split : ∀ a, OrdinaryInduction.SplitData (flag a) U
  compact : ∀ a b, (flag a).parabolicData.compact.coordinate =
    (flag b).parabolicData.compact.coordinate
  meets : ∀ a, (flag a).MeetsCompact

namespace PlaneFlags
variable (F : PlaneFlags P M U r) (hZ : FiniteTypeMultiplicities Z.coaction)

theorem span (a : Grade r) : (F.flag a).parabolicData.parabolic.toSubmodule ⊔
    P.k.toSubmodule = ⊤ := by
  rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
  exact (F.meets a).1

theorem intersection (a : Grade r) (x : (F.flag a).parabolicData.parabolic)
    (hx : x.val ∈ P.k) : x ∈ (F.flag a).parabolicData.parabolicPair.inclusion.range := by
  rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)] at hx
  exact (F.meets a).2 x hx

abbrev character (a : Grade r) (t : Ray) :=
  splitLine (F.flag a) (F.split a) ν ξ (t.val : ℂ)

def variation (a : Grade r) : OrdinaryVariation P Z.V :=
  OrdinaryVariation.of_ray (P := P) (M := M) (F.flag a) Z (F.split a) ν ξ LinearMap.id
    (P.allParameterEvaluations_of_relative M (F.flag a) (F.flag a).parabolicData rfl ρ.separates (F.span a)
      (F.intersection a)) hZ

abbrev member (t : Ray) (a : Grade r) :=
  ordinaryRay (F.flag a) Z (splitLine (F.flag a) (F.split a) ν ξ) t

abbrev eval (t : Ray) (a : Grade r) : (F.member Z ν ξ t a).V →ₗ[ℂ] Z.V :=
  (F.flag a).parameterEvaluation P.preservesBracket (F.character ν ξ a t) Z

def compactPictures : CompactIdentifications (S := F.member Z ν ξ) (F.eval Z ν ξ) :=
  OrdinaryVariation.identifications (F.variation Z ν ξ hZ)

include hZ in
theorem determines (a : Grade r) (t : Ray) :
    SectionFive.CompactEvaluationDetermines (F.member Z ν ξ t a) (F.eval Z ν ξ t a) :=
  (F.variation Z ν ξ hZ a).evaluation_determines (fun _ _ h ↦ h) t

include hZ in
theorem finite (t : Ray) (a : Grade r) :
    FiniteTypeMultiplicities (F.member Z ν ξ t a).coaction := (F.variation Z ν ξ hZ a).finite t


#print axioms determines
#print axioms finite
end PlaneFlags
end ClassicalFPP.SectionSeven
