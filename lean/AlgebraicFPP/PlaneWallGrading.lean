import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallSubalgebra

/-! The normal vector lies in the common fine Levi. The compact inclusions agree there. -/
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

variable [P.pairCoordinates.Presentation] {V : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)}
    {u : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B}
    {M : GKCoordinates B V} [pM : M.Presentation]
    {a b : Grade r} {N : NormalizedData P.pairCoordinates M}
    (R : IsFlag P u (F.H a.val) N)

    {C : Type} [CommRing C] [HopfAlgebra ℂ C]
    {W : LieSubalgebra ℂ (ℂ ⊗[ℝ] g)} {Q : GKCoordinates C W} [pQ : Q.Presentation]
    {z d : Fin r → ℝ} {p q : Fin r ⊕ Fin r}
    {f : C →ₐc[ℂ] B} {I : NormalizedData Q M}
    (hI : InnerFlag.Compatible N f I.parabolicData)
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ)

omit [IsKilling ℂ (ℂ ⊗[ℝ] g)] [P.pairCoordinates.Presentation] in
theorem axial (a : Grade r) (d : Fin r → ℝ) :
    F.H d ∈ SRV.elementCentralizer (F.H a.val) := by
  have e : ⁅F.H d,F.H a.val⁆ = 0 :=
    F.centralizer a d (show F.H a.val ∈ SRV.elementCentralizer (F.H a.val) from lie_self _)
  change ⁅F.H a.val,F.H d⁆ = 0
  rw [← lie_skew,e,neg_zero]

include R hI

theorem relative_grading (hw : W = SRV.elementCentralizer (F.H z))
    (hs : Wall.Point a b p q z) (hd : w d p < w d q) :
    ∃ H : I.parabolicData.parabolic, H.val.val = F.H d ∧
      (I.parabolicData.projection H).val = F.H d ∧
      I.parabolicData.parabolic = nonnegativeAdjointSubalgebra H.val ∧
      LinearMap.range I.parabolicData.radicalEmbedding = positiveAdjointSpace H.val := by
  have hx : F.H d ∈ V := by rw [R.centralizer]; exact F.axial a _
  obtain ⟨Y,hY,he⟩ := F.relative_lift R hI hw ⟨_,hx⟩
  exact ⟨Y,hY,congrArg Subtype.val he,F.relative_at R hI hw hs hd _ hY⟩

theorem relative_inclusion {v : (ℂ ⊗[ℝ] A) →ₐc[ℂ] C}
    {O : NormalizedData P.pairCoordinates Q} (S : IsFlag P v (F.H z) O)
    (t : AlgebraicGroupLieAlgebra ℂ B) :
    (I.parabolicData.ambientPair.inclusion t).val = (M.inclusion t).val := by
  let Y := I.parabolicData.parabolicPair.inclusion t
  have ht : Y.val = I.parabolicData.ambientPair.inclusion t :=
    DFunLike.congr_fun I.parabolicData.parabolic_inclusion t
  have hm : I.parabolicData.projection Y = M.inclusion t :=
    DFunLike.congr_fun I.parabolicData.projection_inclusion t
  have hk : Y.val.val ∈ N.parabolicData.parabolic := by
    exact (congrArg (fun U : LieSubalgebra ℂ W ↦ Y.val ∈ U) hI.parabolic).mp Y.property
  have hv : Y.val.val ∈ V := by
    have he : Y.val.val ∈ P.k := by
      rw [← (show P.inclusion.range = P.k from P.range_eq_fixed)]
      let k := I.parabolicData.compact.tangent t
      exact ⟨O.parabolicData.compact.tangent k,
        (DFunLike.congr_fun O.parabolicData.compact.inclusion_eq k).symm.trans
          ((DFunLike.congr_fun (S.tangent (F.split z)) k).symm.trans
            (congrArg W.incl ((DFunLike.congr_fun I.parabolicData.compact.inclusion_eq t).symm.trans ht.symm)))⟩
    apply (congrArg (fun U : LieSubalgebra ℂ (G) ↦ Y.val.val ∈ U) R.centralizer).mpr
    exact (compact_mem_iff P _ (F.split _) he).mp
      ((congrArg (fun U : LieSubalgebra ℂ (G) ↦ Y.val.val ∈ U) R.parabolic).mp hk)
  exact (congrArg W.incl ht.symm).trans
    ((R.fixed ⟨_,hk⟩ hv).symm.trans (congrArg V.incl ((hI.projection Y ⟨_,hk⟩ rfl).symm.trans hm)))

#print axioms relative_inclusion
#print axioms relative_grading
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
