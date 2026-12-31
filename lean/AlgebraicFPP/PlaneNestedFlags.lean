import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneInnerCoordinate
import AlgebraicFPP.PlaneInnerCompact

/-! The projection identities for two nested real parabolics. -/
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
include S in
theorem levi_retract :
    D.parabolicData.projection.comp (LieSubalgebra.inclusion S.section_le) = LieHom.id := by
  apply LieHom.ext
  intro X
  exact Subtype.ext (S.fixed (LieSubalgebra.inclusion S.section_le X) X.property)

include R S in
theorem refinement (hY : complexificationLieEquiv P.theta Y = -Y)
    (e : r.comp v = u)
    (ha : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      (compactPair P v).adjoint.coact.comp W.incl.toLinearMap)
    {I : NormalizedData Q M} (hI : Compatible F r I.parabolicData)
    (sub : (finP) ≤ (outP))
    (hn : positiveAdjointSpace Y ≤ positiveAdjointSpace H) :
    Nonempty (FlagRefinement F D I) := by
  have core (x : outP) : x.val - (D.parabolicData.projection x).val ∈
      LinearMap.range F.parabolicData.radicalEmbedding := by
    rw [R.radical]
    exact hn (S.difference x)
  have cut (x : outP) : ∃ z : finP, F.parabolicData.projection z = 0 ∧
      z.val = x.val - (D.parabolicData.projection x).val := by
    have h := core x
    rw [F.parabolicData.radical_range] at h
    exact h
  have t := S.tangent hY
  have hj : (W.incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
      D.parabolicData.ambientPair.adjoint.coact.comp W.incl.toLinearMap := by
    rw [S.ambient_adjoint]
    exact ha
  have hy : Y ∈ (outP) :=
    S.section_le ((congrArg (fun U : LieSubalgebra ℂ (G) ↦ Y ∈ U) S.centralizer).mpr (lie_self Y))
  refine ⟨LieSubalgebra.inclusion S.section_le, S.levi_retract,t,hj,sub,?_,?_,?_,
    ⟨Y,hy⟩,S.radical,S.meets,R.inner_meets S hY hI sub (R.composite_inclusion S hY e hI)⟩
  · intro x
    obtain ⟨z,_,hz⟩ := cut x
    rw [hI.parabolic]
    change (D.parabolicData.projection x).val ∈ (finP) ↔ _
    constructor
    · intro h
      have hz' : x.val - (D.parabolicData.projection x).val ∈ (finP) :=
        (congrArg (fun y : G ↦ y ∈ (finP)) hz).mp z.property
      exact (congrArg (fun y : G ↦ y ∈ (finP)) (sub_add_cancel _ _)).mp ((finP).add_mem hz' h)
    · intro h
      have hz' : x.val - (D.parabolicData.projection x).val ∈ (finP) :=
        (congrArg (fun y : G ↦ y ∈ (finP)) hz).mp z.property
      exact (congrArg (fun y : G ↦ y ∈ (finP)) (sub_sub_cancel _ _)).mp ((finP).sub_mem h hz')
  · intro x y h
    let a := LieSubalgebra.inclusion sub x
    obtain ⟨z,hz,ez⟩ := cut a
    have ey : y.val.val = (x - z).val := by
      change y.val.val = a.val - z.val
      rw [ez,sub_sub_cancel]
      exact (congrArg (fun w : W ↦ w.val) h).symm
    exact (show F.parabolicData.projection x = F.parabolicData.projection (x - z)
      by rw [map_sub,hz,sub_zero]).trans (hI.projection y (x - z) ey).symm
  · rw [hI.compact,R.compact,S.compact]
    exact e

#print axioms refinement
end IsFlag
end ClassicalFPP.OrdinaryGrading
