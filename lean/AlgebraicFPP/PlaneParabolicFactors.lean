import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneLeviFactors

/-! The parabolic, projection and modular character in a direct summand. -/
noncomputable section
open CategoryTheory Module Langlands.RealCoveringGroups
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSeven LieAlgebra Representations RationalComodule OrdinaryInduction SectionFour
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A B g m : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
    {P : GKCoordinates A g} [hP : P.Presentation] {M : GKCoordinates B m} [hM : M.Presentation]



variable {D E x y : Type} [CommRing D] [HopfAlgebra ℂ D] [CommRing E] [HopfAlgebra ℂ E]
    [LieRing x] [LieAlgebra ℂ x] [LieRing y] [LieAlgebra ℂ y]
    {L : GKCoordinates D x} [L.Presentation] {Q : GKCoordinates E y} [Q.Presentation]
    {N : NormalizedData P M} {F : NormalizedData Q L}
    (R : DirectFactor y g) {i : m →ₗ⁅ℂ⁆ g} {j : x →ₗ⁅ℂ⁆ y} {H : g}
    (T : Graded N H i) (U : Graded F (R.embed H) j)

local notation "DN" => N.parabolicData
local notation "DF" => F.parabolicData

namespace DirectFactor

include T U in
theorem parabolic_iff (X : y) :
    X ∈ (DF).parabolic ↔ R.fst X ∈ (DN).parabolic := by
  rw [T.par,U.par]
  constructor
  · intro h
    simpa only [R.project] using map_nonnegative _ R.fst h
  intro h
  rw [←R.decompose X]
  apply LieSubalgebra.add_mem
  · exact map_nonnegative _ R.embed h
  apply Graded.at_zero
  rw [R.bracket,show R.fst (R.snd X).val = 0 from (R.snd X).property,lie_zero,map_zero]

def toParabolic : (DF).parabolic →ₗ⁅ℂ⁆ (DN).parabolic where
  toLinearMap := (R.fst.comp (DF).parabolic.incl).toLinearMap.codRestrict
    (DN).parabolic.toSubmodule (fun X ↦ (R.parabolic_iff T U _).mp X.property)
  map_lie' := fun {X Y} ↦ Subtype.ext (R.fst.map_lie X.val Y.val)

local notation "j₁" => R.toParabolic T U
local notation "j₂" => R.snd.comp (DF).parabolic.incl

theorem parabolic_bijective : Function.Bijective ((j₁).prod (j₂)) := by
  constructor
  · intro X Y e
    have e₁ := congrArg Subtype.val (congrArg Prod.fst e)
    have e₂ := congrArg Prod.snd e
    exact Subtype.ext (R.split_bijective.1 (Prod.ext e₁ e₂))
  rintro ⟨Z,w⟩
  obtain ⟨X,hX⟩ := R.split_bijective.2 (Z.val,w)
  have he : R.fst X = Z.val := congrArg Prod.fst hX
  have hs := congrArg Prod.snd hX
  have hx : X ∈ (DF).parabolic := (R.parabolic_iff T U X).mpr (he ▸ Z.property)
  exact ⟨⟨X,hx⟩,Prod.ext (Subtype.ext he) hs⟩

theorem factor_projection (Z : (DF).parabolic) :
    R.both T U ((DF).projection Z) = ((DN).projection ((j₁) Z),R.snd Z.val) := by
  apply Prod.ext
  · change R.linearFactor T U _ = _
    apply T.inj
    rw [R.linearFactor_eq]
    apply Eq.symm
    apply T.agreement
    · have h := congrArg R.fst (U.central ((DF).projection Z))
      rwa [R.fst.map_lie,R.project,map_zero] at h
    have h := map_positive _ R.fst (U.diff Z)
    rw [R.project,map_sub] at h
    exact h
  change R.snd (j ((DF).projection Z)) = R.snd Z.val
  have h := map_positive _ R.snd (U.diff Z)
  rw [R.snd_zero,map_sub] at h
  exact (sub_eq_zero.mp (positive_central (show ⁅(0 : R.fst.ker),_⁆ = 0 from zero_lie _) h)).symm

def blockProjection : ParityTensor.BlockProjection N F (l := R.fst.ker) where
  lin := (j₁)
  res := (j₂)
  prod := R.parabolic_bijective T U
  factors := R.both T U
  faithful := R.both_injective T U
  projects := R.factor_projection T U

theorem on_parabolic (Z : (DF).parabolic) :
    R.split Z.val = (((R.blockProjection T U).lin Z).val,(R.blockProjection T U).res Z) := rfl

#print axioms blockProjection
end DirectFactor
end ClassicalFPP.OrdinaryGrading
