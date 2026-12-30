import ClassicalFPP.PairedMatrixTrace
import ClassicalFPP.SectionEightAreaEvaluation
import ClassicalFPP.SectionEightExteriorDirections

/-! Each coordinate functional is the trace pairing against the opposite
root vector of the corresponding split plane. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 860000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight.StarCoordinates
open Areas
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  {P : CartanPair A g} {D : CompactWeightData P} {n r δ : ℕ}
  (C : StarCoordinates D n) (hd : n = 2*r + δ)

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "I" => Index r δ

local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix (opposite (n := n)))

/-- The defining complex orthogonal Lie representation. -/
def defining : (𝔤) →ₗ⁅ℂ⁆ Matrix J J ℂ := (L).incl.comp C.phi.toLieHom

private theorem trace_negative (a b : Fin n) (Y : alternating (Fin n)) :
    (C.defining (C.negativePlane a b) * C.defining (C.offDiagonal (Y,0))).trace =
      2 * Y.val a b := by
  change ((C.phi (C.negativePlane a b)).val * (C.phi (C.offDiagonal (Y,0))).val).trace = _
  rw [negativePlane,C.phi.apply_symm_apply,paired_trace_entry,C.offDiagonal_matrix]
  rfl

private theorem trace_positive (a b : Fin n) (Y : alternating (Fin n)) :
    (C.defining (C.positivePlane a b) * C.defining (C.offDiagonal (0,Y))).trace =
      2 * Y.val a b := by
  change ((C.phi (C.positivePlane a b)).val * (C.phi (C.offDiagonal (0,Y))).val).trace = _
  rw [positivePlane,C.phi.apply_symm_apply,paired_trace_entry,C.offDiagonal_matrix]
  change 2 * (-Y.val b a) = _
  have hy : Y.val b a = -Y.val a b :=
    congrFun (congrFun (show Y.valᵀ = -Y.val from Y.property) a) b
  rw [hy,neg_neg]

def oppositePlane (hd : n = 2*r + δ) (ε : ℝ) (i : Fin r) : 𝔤 :=
  if ε = 1 then C.splitNegative hd i else C.splitPositive hd i

private theorem plane_entry (B : alternating I) (i : Fin r) :
    (relabel (numbering hd) B).val (planeFirst hd i) (planeSecond hd i) =
      B.val (axis i 0) (axis i 1) := by
  rw [← numbering_first,← numbering_second]
  change B.val ((numbering hd).symm ((numbering hd) (axis i 0)))
    ((numbering hd).symm ((numbering hd) (axis i 1))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem trace_opposite (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (i : Fin r) (B : alternating I) :
    (C.defining (C.oppositePlane hd ε i) * C.defining (C.exteriorDirection hd ε B)).trace =
      2 * areaDual δ (Pi.single i 1) B := by
  rw [areaDual_single]
  rcases hε with rfl|rfl
  · rw [oppositePlane,if_pos rfl,splitNegative,C.exteriorDirection_pos,C.trace_negative,
      plane_entry]
  rw [oppositePlane,if_neg (by norm_num : (-1:ℝ) ≠ 1),splitPositive,C.exteriorDirection_neg,
    C.trace_positive,plane_entry]

end ClassicalFPP.SectionEight.StarCoordinates
