import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagReselectAxes
import AlgebraicFPP.IntegralFlagSelected

set_option Elab.async false

noncomputable section
open Langlands.HarishChandra
open CategoryTheory Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra Module
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
variable {A B g₀ l : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l]
  {P : CartanPair A g₀} [ρP : P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)


open OrdinaryGrading SectionSeven SectionSeven.SignedOrder CategoryTheory
namespace IntegralDatum
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option maxRecDepth 2700
/-- The map from the ordinary standard module at the initial parameter. -/
def ProjectsOnto (S J : Representations.{0} P.pairCoordinates) : Prop :=
  ∃ p : S ⟶ J, Function.Surjective (Representations.linearMap p)

variable {S J : Representations.{0} P.pairCoordinates}

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem ProjectsOnto.subquotient (h : ProjectsOnto S J) :
    Representations.IsSubquotient J S :=
  ⟨S, 𝟙 S, h.choose, fun _ _ eq ↦ eq, h.choose_spec⟩

omit [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
theorem ProjectsOnto.move {S' : Representations.{0} P.pairCoordinates}
    (h : ProjectsOnto S J) (he : S' = S) : ProjectsOnto S' J := he ▸ h

/-- For an arbitrary deformation direction, specialization at zero
is the original normalized representation. -/
theorem at_zero {U : Type} [AddCommGroup U] [Module ℂ U] {r : ℕ}
    (F : PlaneFlags P M U r) (η₀ ξ : Dual ℂ U) (b : Grade r)
    (h : ProjectsOnto (F.series Z η₀ b) J) :
    ProjectsOnto (F.member Z η₀ ξ origin b) J := by
  apply h.move
  simp only [PlaneFlags.member,PlaneFlags.series,ordinaryRay,splitLine,origin,
    Complex.ofReal_zero,zero_smul,add_zero]

#print axioms ProjectsOnto.subquotient
#print axioms at_zero
end IntegralDatum
end ClassicalFPP.SectionSix
