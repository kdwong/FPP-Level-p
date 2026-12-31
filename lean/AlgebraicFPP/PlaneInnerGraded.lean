import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneRelativeGrading
import AlgebraicFPP.PlaneGradedInduction

/-! The grading and compact restriction of the inner induction on the zero face. -/
noncomputable section
open CategoryTheory Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix OrdinaryInduction RationalComodule
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionSeven SectionSeven.SignedOrder
variable {A B g : Type} [CommRing B] [HopfAlgebra ℂ B] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g}
  {r : ℕ} {J : Type} [Fintype J] [DecidableEq J]


namespace IsFlag
variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B} {M : GKCoordinates B V} [pM : M.Presentation]
    {N : NormalizedData P.pairCoordinates M} {H : ℂ ⊗[ℝ] g}


variable {C : Type} [CommRing C] [HopfAlgebra ℂ C] {Y : ℂ ⊗[ℝ] g}
    {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
    {L : GKCoordinates C (SRV.elementCentralizer Y)} [L.Presentation]
    {O : NormalizedData P.pairCoordinates L} {I : NormalizedData L M}
    (R : IsFlag P u H N) (S : IsFlag P v Y O) (T : FlagRefinement N O I)

include R S T in
theorem inner_parabolic :
    I.parabolicData.parabolic = N.parabolicData.parabolic.comap (SRV.elementCentralizer Y).incl := by
  ext x
  have hx : x.val ∈ O.parabolicData.parabolic := by
    rw [S.parabolic]
    exact Graded.at_zero x.property
  let z : O.parabolicData.parabolic := ⟨x.val,hx⟩
  have he : O.parabolicData.projection z = x := Subtype.ext (S.fixed z x.property)
  have h := T.fibre z
  rw [he] at h
  exact h

include R S T in
theorem inner_graded (h : V ≤ SRV.elementCentralizer Y) :
    ∃ H₀ : SRV.elementCentralizer Y, H₀.val = H ∧ Graded I H₀ (LieSubalgebra.inclusion h) := by
  have hH : H ∈ V := by
    rw [R.centralizer]
    exact lie_self H
  exact ⟨⟨H,h hH⟩,rfl,R.relative S T (R.inner_parabolic S T) _ rfl h⟩

include R S T in
theorem inner_compact : I.parabolicData.compact.coordinate.comp v = u :=
  (congrArg I.parabolicData.compact.coordinate.comp S.compact.symm).trans
    (T.restrict.trans R.compact)

#print axioms inner_graded
end IsFlag
end ClassicalFPP.OrdinaryGrading
