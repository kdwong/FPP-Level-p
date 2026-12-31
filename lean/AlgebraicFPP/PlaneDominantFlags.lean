import SharedGK.Modules.Basic
import AlgebraicFPP.PlanePositiveFlags
import AlgebraicFPP.PlaneNestedFlags
import AlgebraicFPP.PlaneCoarseRestriction

/-! Relative ordinary induction at a weakly dominant real parameter. -/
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

namespace SplitMatrices
variable (F : SplitMatrices P r J)

local notation "G" => ℂ ⊗[ℝ] g
theorem lt_of_dominant {y : Fin r → ℝ} {d : Grade r}
    (hd : Dominant y d) (i j : Spaces r) (h : eigenvalue y i < eigenvalue y j) :
    eigenvalue d.val i < eigenvalue d.val j := by
  rcases lt_trichotomy (eigenvalue d.val i) (eigenvalue d.val j) with l|e|l
  · exact l
  · exact (h.ne (congrArg (eigenvalue y) (grade_injective d e))).elim
  exact (h.not_ge (hd.relative j i l)).elim

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
  {C : Type} [CommRing C] [HopfAlgebra ℂ C] {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W' : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W'} [pQ : Q.Presentation]
  {b : Grade r} {z : Fin r → ℝ}
  {D : NormalizedData P.pairCoordinates Q}
  {N : NormalizedData P.pairCoordinates M}
  (R : IsFlag P u (F.H b.val) N) (S : IsFlag P v (F.H z) D)

include R S in
theorem nested (hd : Dominant z b)
    (ha : (W'.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W'.incl.toLinearMap)
    {f : C →ₐc[ℂ] (B)} (e : f.comp v = (u))
    {I : NormalizedData Q M}
    (hI : InnerFlag.Compatible N f I.parabolicData) :
    Nonempty (FlagRefinement N D I) := by
  refine R.refinement S (F.split z) e ha hI ?_
    ((F.axes b.val).positive_le (F.axes z) F.faithful (lt_of_dominant hd))
  rw [R.parabolic,S.parabolic]
  exact (F.axes b.val).flags_le (F.axes z) F.faithful (lt_of_dominant hd)

include R S in
theorem induce_inside (hd : Dominant z b)
    (ha : (W'.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W'.incl.toLinearMap)
    {f : C →ₐc[ℂ] (B)} (e : f.comp v = (u)) :
    ∃ I : NormalizedData Q M,
      InnerFlag.Compatible N f I.parabolicData ∧ Nonempty (FlagRefinement N D I) := by
  obtain ⟨I,hI⟩ := R.inner S (F.real _) (F.split _) (F.real _) (F.split _) e ha
  exact ⟨I,hI,F.nested R S hd ha e hI⟩

#print axioms nested
#print axioms induce_inside
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
