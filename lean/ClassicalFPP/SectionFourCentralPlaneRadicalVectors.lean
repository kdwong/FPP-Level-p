import ClassicalFPP.CartanGradingEigenspaces
import ClassicalFPP.SectionFourCentralOrdinaryPositivePlaneRoot
import ClassicalFPP.SectionFourCentralOrdinaryNestedRadicals

/-! The positive plane root vectors belong to the actual relative
compact-Cartan nilradical, with their specified ambient images. -/

noncomputable section

open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

open RealPlane
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (mu : Fin n → ℤ) (hmu : Antitone mu)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, mu i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "R" => originalContentParabolic n mu hmu
  (central_signedContent_ne_zero s hpos mu hlen hform)
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform

include hpos hmu hlen hform

theorem centralOrdinaryPositivePlaneRoot_mem_originalRadical
    (q : Fin (n - s)) (hq : q.val < s) :
    centralOrdinaryPositivePlaneRoot s hs q hq ∈ (R).u := by
  have he : centralOrdinaryPositivePlaneRoot s hs q hq ∈
      (LieAlgebra.ad ℂ g (originalNativeParameterElement n (signedContent mu))).eigenspace 1 := by
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅originalNativeParameterElement n (signedContent mu),
      centralOrdinaryPositivePlaneRoot s hs q hq⁆ = (1 : ℂ) • _
    simpa only [one_smul] using
      centralOrdinaryPositivePlaneRoot_grading s hs hpos mu hmu hlen hform q hq
  exact cartanGrading_positive_eigenspace_le (originalNativeFullCartan n)
    (originalNativeFullCartanParameter n (signedContent mu)) 1 (by norm_num) he

theorem centralOriginal_exists_positivePlane_radical_vector
    (q : Fin (n - s)) (hq : q.val < s) :
    ∃ v : (N).radical.V, (N).radicalEmbedding v =
      (E) (centralOrdinaryPositivePlaneFiber s hs q hq) := by
  have hx : centralOrdinaryPositivePlaneRoot s hs q hq ∈ LinearMap.range
      ((G).levi.incl.toLinearMap.comp (N).radicalEmbedding) := by
    rw [centralOriginalCommonCartanRadicalEmbedding_range]
    exact ⟨centralOrdinaryPositivePlaneRoot_mem_originalRadical
      s hs hpos mu hmu hlen hform q hq,
      ((E) (centralOrdinaryPositivePlaneFiber s hs q hq)).property⟩
  obtain ⟨v, hv⟩ := hx
  exact ⟨v, Subtype.ext hv⟩

/-- The actual relative nilradical vector with the prescribed positive
plane root as its ambient image. -/
def centralOriginalPlaneRadicalVector (q : Fin (n - s)) (hq : q.val < s) : (N).radical.V :=
  Classical.choose (centralOriginal_exists_positivePlane_radical_vector
    s hs hpos mu hmu hlen hform q hq)

theorem centralOriginalPlaneRadicalVector_embedding
    (q : Fin (n - s)) (hq : q.val < s) :
    (N).radicalEmbedding (centralOriginalPlaneRadicalVector s hs hpos mu hmu hlen hform q hq) =
      (E) (centralOrdinaryPositivePlaneFiber s hs q hq) :=
  Classical.choose_spec (centralOriginal_exists_positivePlane_radical_vector
    s hs hpos mu hmu hlen hform q hq)

end ClassicalFPP.SectionFour
