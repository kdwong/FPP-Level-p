import AlgebraicFPP.Symplectic.OrdinaryActionFormula
import ClassicalFPP.SectionFourMovingSignEvaluation

/-! Comparison of the evaluated actions in the prescribed ordinary family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

section Central

variable {r s j b : ℕ} (hs : 2 * s ≤ r) (hpos : 0 < s)
    (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

variable (J : SRV.InductionGeometry (centralOriginalCartanGeometry s hs hpos η hη hlen hform)
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
      (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    (Z : Representations.{0} J.leviPair)
    (ν : Module.Dual ℂ (centralOriginalCartanGeometry s hs hpos η hη hlen hform).splitSpace)
    (E : Finset (centralOrdinaryLineIndices (n := r) s)) (v : ℂ)

/-- The difference of the evaluated actions at two parameters on the
same compact type is the actual moving split functional times the common
inducing-fibre evaluation. The comparison is made on the two ordinary
inductions with the same Levi coefficient. -/
abbrev centralMovingLine_compactEvaluation_sub
    {U : Type} [AddCommGroup U] [Module ℂ U]
    [c : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r) U] :=
  let d := centralMovingLineDirection hs hpos η hη hlen hform E
  (originalSymplecticCartanPair r).movingFibreFormula_of_extension (M := J.leviPair) (U := U)
    J.data.outer J.data.outerSplit Z ν d v (d.comp J.splitProjection)
    (centralOrdinaryParabolic_tangent_sum hs hpos η hη hlen hform J)
    (fun Y ↦ congrArg d (J.outer_split Y))
    (centralMovingLineDirection_compact_zero hs hpos η hη hlen hform J E) c

end Central

end ClassicalFPP.SectionFour
