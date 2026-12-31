import SharedGK.Modules.Basic
import AlgebraicFPP.PlaneWallNormal
import AlgebraicFPP.PlaneRestrictedGrades
import AlgebraicFPP.PlaneDominantFlags
import AlgebraicFPP.PlaneInnerTrace

/-! Identification of the two relative radicals at an adjacent crossing. -/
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

include R hI

theorem relative_radical (X : W) :
    X ∈ LinearMap.range I.parabolicData.radicalEmbedding ↔
      X.val ∈ positiveAdjointSpace (F.H a.val) := by
  have he := hI.radical X.val
  rw [R.radical,and_iff_left X.property,LinearMap.range_comp] at he
  rw [←he]
  exact ⟨fun h ↦ ⟨X,h,rfl⟩,fun ⟨Y,hy,he⟩ ↦ (Subtype.ext he : Y = X) ▸ hy⟩

theorem relative_at (hw : W = SRV.elementCentralizer (F.H z))
    (hs : Wall.Point a b p q z) (hd : w d p < w d q) (Y : W) (he : Y.val = F.H d) :
    I.parabolicData.parabolic = nonnegativeAdjointSubalgebra Y ∧
    LinearMap.range I.parabolicData.radicalEmbedding = positiveAdjointSpace Y := by
  have hY : F.R.Grading ((F.L.comp W.incl) Y) (eigenvalue d) := by
    change F.R.Grading (F.L Y.val) _
    rw [he]
    exact F.axes d
  constructor
  · rw [hI.parabolic,R.parabolic]
    exact MatrixResolution.Grading.on_centralizer F.faithful (F.axes z) hw
      (F.axes a.val) hY (hs.restriction hd)
  ext X
  rw [F.relative_radical R hI]
  exact MatrixResolution.Grading.positive_on_centralizer F.faithful (F.axes z) hw
    (F.axes a.val) hY (hs.restriction hd) X

theorem relative_lift (hw : W = SRV.elementCentralizer (F.H z))
    (X : V) : ∃ Y : I.parabolicData.parabolic, Y.val.val = X.val ∧
      I.parabolicData.projection Y = X := by
  have hx : X.val ∈ SRV.elementCentralizer (F.H a.val) := by rw [←R.centralizer]; exact X.property
  have hW : X.val ∈ W := by rw [hw]; exact F.centralizer a _ hx
  have hp : X.val ∈ N.parabolicData.parabolic := by
    rw [R.parabolic]
    exact adjointCentralizer_le_nonnegative _ hx
  let Y : I.parabolicData.parabolic := ⟨⟨_,hW⟩,by rw [hI.parabolic]; exact hp⟩
  refine ⟨Y,rfl,(hI.projection Y ⟨_,hp⟩ rfl).trans ?_⟩
  exact Subtype.ext (R.fixed _ X.property)

#print axioms relative_at
#print axioms relative_lift
end SplitMatrices
end ClassicalFPP.OrdinaryGrading
