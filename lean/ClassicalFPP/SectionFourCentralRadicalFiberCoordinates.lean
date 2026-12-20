import ClassicalFPP.SectionFourCentralPlaneRadicalVectors
import ClassicalFPP.SectionFourCentralOrdinaryFiberRadicalTrace
import ClassicalFPP.SectionFourCentralOrdinaryPlaneParabolicFunctional
import ClassicalFPP.SectionFourPlaneNilpotentCoordinates

/-! Coordinates of the actual relative nilradical: one positive root
line on every paired plane and zero on every scalar line factor. -/

noncomputable section

open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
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

local notation "G" => centralOriginalCartanGeometry s hs hpos mu hmu hlen hform
local notation "E" => centralRealOrdinaryLeviFiberLieEquiv s hs
local notation "L" => centralOrdinaryFiberLieAlgebras s hs
local notation "R" => originalContentParabolic n mu hmu
  (central_signedContent_ne_zero s hpos mu hlen hform)
local notation "N" => centralOriginalCommonCartanRelativeData s hs hpos mu hmu hlen hform

def centralOriginalRadicalFiberCoordinates : (N).radical.V →ₗ[ℂ] L :=
  (E).symm.toLinearMap.comp (N).radicalEmbedding

theorem centralOriginalRadicalFiberCoordinates_embedding (v : (N).radical.V) :
    (E) (centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform v) =
      (N).radicalEmbedding v := (E).apply_symm_apply _

theorem centralOriginalRadicalFiberCoordinates_injective :
    Function.Injective (centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform) :=
  (E).symm.injective.comp (N).radical_injective

theorem centralOriginalRadicalFiberCoordinates_mem_originalRadical (v : (N).radical.V) :
    ((E) (centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform v)).val ∈ (R).u := by
  rw [centralOriginalRadicalFiberCoordinates_embedding]
  have hx : (G).levi.incl ((N).radicalEmbedding v) ∈ LinearMap.range
      ((G).levi.incl.toLinearMap.comp (N).radicalEmbedding) := ⟨v, rfl⟩
  rw [centralOriginalCommonCartanRadicalEmbedding_range] at hx
  exact hx.1

private def gradingInOrdinary : (G).levi :=
  LieSubalgebra.inclusion (G).cartan_le_ordinaryLevi
    (⟨originalNativeParameterElement n (signedContent mu),
      centralParameter_mem_commonCartan s hs _
        (central_normal_content_paired_neg s hs mu hlen hform)⟩ : (G).cartan)

local notation "Z" => gradingInOrdinary s hs hpos mu hmu hlen hform
local notation "F[" v "]" => centralOriginalRadicalFiberCoordinates s hs hpos mu hmu hlen hform v

theorem centralOriginalRadicalFiberCoordinates_trace (v : (N).radical.V) (q : Fin (n - s)) :
    Matrix.trace ((F[v]) q) = 0 :=
  centralOriginalRadical_fiber_trace_one s hs mu hmu _ (Z) rfl (F[v])
    (centralOriginalRadicalFiberCoordinates_mem_originalRadical s hs hpos mu hmu hlen hform v) q

theorem centralOriginalRadicalFiberCoordinates_Cartan_trace
    (v : (N).radical.V) (q : Fin (n - s)) (hq : q.val < s) :
    Matrix.trace (planeH.val * centralOrdinaryPlaneLieProjection s hs q hq (F[v])) = 0 :=
  centralOriginalRadical_paired_Cartan_trace s hs mu hmu _ hlen hform (Z) rfl (F[v])
    (centralOriginalRadicalFiberCoordinates_mem_originalRadical s hs hpos mu hmu hlen hform v) q hq

theorem centralOriginalRadicalFiberCoordinates_upper
    (v : (N).radical.V) (q : Fin (n - s)) (hq : q.val < s) :
    planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q hq (F[v])) 1 0 = 0 := by
  have hu := centralOriginalRadicalFiberCoordinates_mem_originalRadical s hs hpos mu hmu hlen hform v
  rw [centralOriginalRadicalFiberCoordinates_embedding] at hu
  let x : centralOriginalCartanParabolic s hs hpos mu hmu hlen hform :=
    ⟨(N).radicalEmbedding v, (R).radical_le_parabolic hu⟩
  exact centralOriginalCartanParabolic_plane_upper s hs hpos mu hmu hlen hform q hq x

theorem centralOriginalRadicalFiberCoordinates_positive_line
    (v : (N).radical.V) (q : Fin (n - s)) (hq : q.val < s) :
    centralOrdinaryPlaneLieProjection s hs q hq (F[v]) =
      planeIsotropicLieMatrix (centralOrdinaryDerivedPlaneProjection s hs q hq (F[v])) 0 1 •
        planeE.val := by
  let e := centralOrdinaryPlaneIndex s hs q hq
  have ht : Matrix.trace (centralOrdinaryPlaneLieProjection s hs q hq (F[v])) = 0 := by
    have h := e.sum_comp (fun i ↦ (F[v]) q i i)
    exact h.trans (centralOriginalRadicalFiberCoordinates_trace s hs hpos mu hmu hlen hform v q)
  exact plane_eq_positiveRoot_of_trace_upper _ ht
    (centralOriginalRadicalFiberCoordinates_Cartan_trace s hs hpos mu hmu hlen hform v q hq)
    (centralOriginalRadicalFiberCoordinates_upper s hs hpos mu hmu hlen hform v q hq)

theorem centralOriginalRadicalFiberCoordinates_line_zero
    (v : (N).radical.V) (q : Fin (n - s)) (hq : s ≤ q.val) : (F[v]) q = 0 := by
  let I := {i : Fin n // centralSplitAxis s hs i = q}
  have hc : Fintype.card I = 1 := by
    rw [centralSplitAxis_fiber_card, if_neg (by omega)]
  let e : I ≃ Fin 1 := Fintype.equivOfCardEq (by simpa using hc)
  have ht : Matrix.trace (Matrix.reindex e e ((F[v]) q)) = 0 :=
    (e.symm.sum_comp (fun i ↦ (F[v]) q i i)).trans
      (centralOriginalRadicalFiberCoordinates_trace s hs hpos mu hmu hlen hform v q)
  apply (Matrix.reindexRingEquiv ℂ e).injective
  rw [map_zero]
  ext i k
  fin_cases i
  fin_cases k
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_succ] using ht

end ClassicalFPP.SectionFour
