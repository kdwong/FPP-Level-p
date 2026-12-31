import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInnerTrace
import AlgebraicFPP.Symplectic.LeviRestrictionSquare

/-! The compact intersection for the relative parabolic and its restriction map. -/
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
variable {A B g : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
local notation "G" => ℂ ⊗[ℝ] g
local notation "O" => compactPair P u



namespace IsFlag
open SectionFour SectionSeven SectionSeven.InnerFlag
variable {C : Type} [CommRing C] [HopfAlgebra ℂ C]
  {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
  {W V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
  {H Y : ℂ ⊗[ℝ] g}
  {Q : GKCoordinates C W} [pQ : Q.Presentation]
  {M : GKCoordinates B V} [pM : M.Presentation]
  {F : NormalizedData P.pairCoordinates M} {D : NormalizedData P.pairCoordinates Q}
  {r : C →ₐc[ℂ] B} (R : IsFlag P u H F) (S : IsFlag P v Y D)
local notation "finP" => F.parabolicData.parabolic
local notation "outP" => D.parabolicData.parabolic

open SectionFive.QuaternionicRay

include R in
theorem ambient_tangent (d : AlgebraicGroupLieAlgebra ℂ B) :
    F.parabolicData.ambientPair.inclusion d = P.inclusion (coordinateTangentMap u d) := by
  have e : F.parabolicData.compact.tangent d =
      coordinateTangentMap F.parabolicData.compact.coordinate d :=
    tangentFunctional_injective ((F.parabolicData.compact.tangent_eq d).symm.trans
      (coordinateTangentMap_functional _ d).symm)
  rw [R.compact] at e
  exact (DFunLike.congr_fun F.parabolicData.compact.inclusion_eq d).trans (congrArg P.inclusion e)

include R in
theorem ambient_adjoint :
    F.parabolicData.ambientPair.adjoint.coact = (corestrictRationalComodule u.toCoalgHom P.adjoint).coact := by
  rw [F.parabolicData.compact.adjoint_eq,R.compact]
  rfl

include R S in
theorem inner (hr : complexificationConjugation g H = H)
    (hp : complexificationLieEquiv P.theta H = -H)
    (hs : complexificationConjugation g Y = Y)
    (hY : complexificationLieEquiv P.theta Y = -Y)
    (e : r.comp v = u)
    (ha : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W.incl.toLinearMap) :
    ∃ I : NormalizedData Q M, Compatible F r I.parabolicData := by
  have ht : W.incl.comp (coordinateRestrictedPair Q r).inclusion = F.parabolicData.ambientPair.inclusion := by
    apply LieHom.ext
    intro d
    let c := coordinateTangentMap r d
    exact (DFunLike.congr_fun (S.tangent hY) c).trans ((S.ambient_tangent c).trans
      ((congrArg P.inclusion (tangent_comp v r u e d)).trans (R.ambient_tangent d).symm))
  have hj := restrict_adjoint r Q.adjoint (corestrictRationalComodule v.toCoalgHom P.adjoint)
    W.incl.toLinearMap ha
  rw [corestrict_comp v r u e,← R.ambient_adjoint] at hj
  obtain ⟨I,hi⟩ := InnerFlag.relative F r pM.separates ht hj
  exact ⟨normalizedDataOfTraceZero I (R.inner_trace S hr hp hs hY hi),hi⟩

include S R in
theorem composite_inclusion (hY : complexificationLieEquiv P.theta Y = -Y)
    (e : r.comp v = u) {I : NormalizedData Q M} (hI : Compatible F r I.parabolicData) :
    W.incl.comp I.parabolicData.ambientPair.inclusion = F.parabolicData.ambientPair.inclusion := by
  apply LieHom.ext
  intro d
  have ht : I.parabolicData.compact.tangent d =
      coordinateTangentMap I.parabolicData.compact.coordinate d :=
    tangentFunctional_injective ((I.parabolicData.compact.tangent_eq d).symm.trans
      (coordinateTangentMap_functional _ d).symm)
  rw [hI.compact] at ht
  let c := coordinateTangentMap r d
  exact (congrArg W.incl ((DFunLike.congr_fun I.parabolicData.compact.inclusion_eq d).trans
    (congrArg Q.inclusion ht))).trans ((DFunLike.congr_fun (S.tangent hY) c).trans
    ((S.ambient_tangent c).trans
      ((congrArg P.inclusion (tangent_comp v r u e d)).trans (R.ambient_tangent d).symm)))

#print axioms inner
#print axioms composite_inclusion
end IsFlag
end ClassicalFPP.OrdinaryGrading
