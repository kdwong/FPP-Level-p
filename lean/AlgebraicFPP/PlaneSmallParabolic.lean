import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneParabolicFactors

/-! The inclusion of the small linear Levi and its normalized parabolic. -/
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
theorem small_lift (Z : m) : ∃ w, j w = R.embed (i Z) := by
  change R.embed (i Z) ∈ j.range
  rw [U.levi]
  change ⁅R.embed H,R.embed (i Z)⁆ = 0
  rw [← R.embed.map_lie,T.central,map_zero]

def small : m →ₗ⁅ℂ⁆ x where
  toFun X := (R.small_lift T U X).choose
  map_add' X Y := U.inj (by
    rw [map_add j,(R.small_lift T U _).choose_spec,(R.small_lift T U _).choose_spec,
      (R.small_lift T U _).choose_spec,map_add,map_add])
  map_smul' c X := U.inj (by
    rw [map_smul j,(R.small_lift T U _).choose_spec,(R.small_lift T U _).choose_spec,
      map_smul,map_smul];rfl)
  map_lie' {X Y} := U.inj (by
    rw [j.map_lie,(R.small_lift T U _).choose_spec,(R.small_lift T U _).choose_spec,
      (R.small_lift T U _).choose_spec,i.map_lie,R.embed.map_lie])

theorem small_apply (Z : m) : j (R.small T U Z) = R.embed (i Z) := (R.small_lift T U Z).choose_spec

theorem small_parabolic [FiniteDimensional ℂ g] [FiniteDimensional ℂ y]
    (z : (DN).parabolic) : ∃ t : (DF).parabolic,
    t.val = R.embed z.val ∧ (DF).projection t = R.small T U ((DN).projection z) ∧
      F.halfDensity.differential t = N.halfDensity.differential z := by
  have ht : R.embed z.val ∈ (DF).parabolic := by
    rw [R.parabolic_iff T U,R.project]
    exact z.property
  let t : (DF).parabolic := ⟨_,ht⟩
  refine ⟨t,rfl,?_,?_⟩
  · apply U.inj
    rw [R.small_apply]
    apply U.agreement
    · rw [←R.embed.map_lie,T.central,map_zero]
    change R.embed z.val - _ ∈ _
    rw [←map_sub]
    exact map_positive _ R.embed (T.diff z)
  · have h : (R.blockProjection T U).lin t = z := Subtype.ext (R.project z.val)
    rw [(R.blockProjection T U).density,h]

#print axioms small_parabolic
end DirectFactor
end ClassicalFPP.OrdinaryGrading
