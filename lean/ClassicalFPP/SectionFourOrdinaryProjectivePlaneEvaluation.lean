import ClassicalFPP.SectionFourOrdinaryPlaneCompactEvaluation
import ClassicalFPP.SectionFourPlaneProjectiveStringEquiv

/-! Compact evaluation on an original real inducing plane in the
projective-line realization. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

open RealPlane

variable {n s j b : ℕ} (hs : 2 * s ≤ n) (hpos : 0 < s)
    (η : Fin n → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = n)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "O₀" => centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "F" => (fun q : Fin (n - s) ↦ {i : Fin n // centralSplitAxis s hs i = q})
local notation "C" => centralLinearLeviCoordinates s hs hpos η hη hlen hform

/-- For the degree-two coefficient on a chosen inducing plane, evaluation
at the original real compact point gives the projective-line action of
its defining orthogonal block. -/
theorem centralOrdinary_realPoint_projectivePlaneAction
    (p : O₀ →ₐ[ℝ] ℝ) (q : LinearLeviPlaneIndices (F)) (v : planeDiscreteCarrier) :
    let A := atPoint ((complexPoint O₀ p).comp ((C).compact q).toAlgHom)
      (planeDiscreteRationalCompact 2 (by decide))
    let g := centralOrdinary_realPoint_planeCompactElement hs hpos η hη hlen hform p q
    (planeProjectiveStringEquiv (A v)).val =
      planeProjectiveFunctionRepresentation g.val (planeProjectiveStringEquiv v).val := by
  dsimp only
  rw [centralOrdinary_realPoint_planeCompactAction hs hpos η hη hlen hform p q]
  exact planeProjectiveStringEquiv_compact _ v

end ClassicalFPP.SectionFour

