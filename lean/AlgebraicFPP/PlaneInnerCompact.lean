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

include S in
theorem section_le : W ≤ (outP) := by
  rw [S.parabolic]
  exact le_trans (le_of_eq S.centralizer) (adjointCentralizer_le_nonnegative _)

include R S in
theorem inner_meets (hY : complexificationLieEquiv P.theta Y = -Y)
    {I : NormalizedData Q M} (hI : Compatible F r I.parabolicData) (sub : (finP) ≤ (outP))
    (ht : W.incl.comp I.parabolicData.ambientPair.inclusion = F.parabolicData.ambientPair.inclusion) :
    I.MeetsCompact := by
  have hQ (d : AlgebraicGroupLieAlgebra ℂ C) :
      (Q.inclusion d).val ∈ P.pairCoordinates.inclusion.range :=
    ⟨D.parabolicData.compact.tangent d, (DFunLike.congr_fun D.parabolicData.compact.inclusion_eq d).symm.trans
      (DFunLike.congr_fun (S.tangent hY) d).symm⟩
  constructor
  · refine top_unique ?_
    intro X _
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp
      (show X.val ∈ (finP).toSubmodule ⊔ P.pairCoordinates.inclusion.range.toSubmodule from
        (by rw [R.meets.1]; exact Submodule.mem_top))
    have hzD : z ∈ outP := by
      rw [eq_sub_iff_add_eq'.mpr e]
      exact (outP).sub_mem (S.section_le X.property) (sub hy)
    obtain ⟨d,hd⟩ := S.meets.2 ⟨z,hzD⟩ hz
    have hd' : (Q.inclusion d).val = z :=
      (DFunLike.congr_fun (S.tangent hY) d).trans
      ((DFunLike.congr_fun D.parabolicData.parabolic_inclusion d).symm.trans
        (congrArg (fun x : outP ↦ x.val) hd))
    have he : (X - Q.inclusion d).val = y :=
      (congrArg (fun w ↦ X.val - w) hd').trans (eq_sub_iff_add_eq.mpr e).symm
    refine Submodule.mem_sup.mpr ⟨X - Q.inclusion d,?_,Q.inclusion d,⟨d,rfl⟩,sub_add_cancel _ _⟩
    rw [hI.parabolic]
    change (X - Q.inclusion d).val ∈ finP
    rw [he]
    exact hy
  · rintro x ⟨d,hd⟩
    have hx : x.val.val ∈ finP := by
      exact (congrArg (fun U : LieSubalgebra ℂ W ↦ x.val ∈ U) hI.parabolic).mp x.property
    obtain ⟨a,ha⟩ := R.meets.2 ⟨x.val.val,hx⟩
      ((congrArg (fun w : W ↦ w.val ∈ P.pairCoordinates.inclusion.range) hd).mp (hQ d))
    exact ⟨a,Subtype.ext (Subtype.ext ((congrArg W.incl
      (DFunLike.congr_fun I.parabolicData.parabolic_inclusion a)).trans
        ((DFunLike.congr_fun ht a).trans
          ((DFunLike.congr_fun F.parabolicData.parabolic_inclusion a).symm.trans
            (congrArg (fun x : finP ↦ x.val) ha)))))⟩

#print axioms inner_meets
end IsFlag
end ClassicalFPP.OrdinaryGrading
