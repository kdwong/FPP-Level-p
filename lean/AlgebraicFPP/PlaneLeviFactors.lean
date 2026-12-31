import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneGradedInduction

/-! Projection of the inducing Levi onto the general linear and orthogonal ideals. -/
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
theorem in_linear (Z : x) : ∃ X : m, i X = R.fst (j Z) := by
  change R.fst (j Z) ∈ i.range
  rw [T.levi]
  change ⁅H,R.fst (j Z)⁆ = 0
  have h := congrArg R.fst (U.central Z)
  rwa [R.fst.map_lie,R.project,map_zero] at h

local notation "a₁" => R.in_linear T U

def linearFactor : x →ₗ⁅ℂ⁆ m where
  toFun X := ((a₁) X).choose
  map_add' X Y := T.inj (by
    rw [map_add i,((a₁) _).choose_spec,((a₁) _).choose_spec,((a₁) _).choose_spec,map_add,map_add])
  map_smul' c X := T.inj (by
    rw [map_smul i,((a₁) _).choose_spec,((a₁) _).choose_spec,map_smul,map_smul]; rfl)
  map_lie' {X Y} := T.inj (by
    rw [i.map_lie,((a₁) _).choose_spec,((a₁) _).choose_spec,((a₁) _).choose_spec,
      j.map_lie,R.fst.map_lie])

theorem linearFactor_eq (X : x) : i (R.linearFactor T U X) = R.fst (j X) := ((a₁) X).choose_spec

def both : x →ₗ⁅ℂ⁆ m × R.fst.ker := (R.linearFactor T U).prod (R.snd.comp j)

theorem both_injective : Function.Injective (R.both T U) := by
  intro X Y h
  apply U.inj
  apply R.split_bijective.1
  have hs := congrArg Prod.snd h
  exact Prod.ext ((R.linearFactor_eq T U X).symm.trans
    ((congrArg i (congrArg Prod.fst h)).trans (R.linearFactor_eq T U Y))) hs

theorem both_onto : Function.Surjective (R.both T U) := by
  rintro ⟨Z,w⟩
  obtain ⟨Y,hY⟩ := R.split_bijective.2 (i Z,w)
  have hy : R.fst Y = i Z := congrArg Prod.fst hY
  have hm : Y ∈ j.range := by
    rw [U.levi]
    change ⁅R.embed H,Y⁆ = 0
    rw [R.bracket,hy,T.central,map_zero]
  obtain ⟨X,rfl⟩ := hm
  have hs := congrArg Prod.snd hY
  exact ⟨X,Prod.ext (T.inj ((R.linearFactor_eq T U X).trans hy)) hs⟩

#print axioms both_onto
#print axioms both_injective
end DirectFactor
end ClassicalFPP.OrdinaryGrading
