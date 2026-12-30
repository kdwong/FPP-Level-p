import AlgebraicFPP.UnitarySectionExistence
import AlgebraicFPP.UnitarySectionPolynomial
import AlgebraicFPP.UnitarySectionRegular
import AlgebraicFPP.InvariantAdjoin
import AlgebraicFPP.RegularSection

/-! Invariant extension for every signature of the unitary group. -/
noncomputable section
open Matrix LieAlgebra
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitarySection
open ABPTV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {s : I → Bool}
local notation "M" => Matrix I I ℂ

/-- Every homogeneous polynomial invariant under the block-diagonal
Lie algebra has, on the two off-diagonal blocks, the same values as a
homogeneous polynomial invariant under the full matrix Lie algebra. -/
theorem invariant_extension (s : I → Bool) :
    InvariantExtension (compact s).incl (tangent s) := by
  obtain ⟨r,⟨T⟩⟩ := exists_frame s
  obtain ⟨x,hx,he⟩ := regular_coordinates (Fin r)
  intro n f hf
  obtain ⟨F,hF,hφ⟩ := invariant_of_adjoin T.sectionMap f (Set.Subset.refl _)
    (T.section_polynomial f hf)
  refine ⟨F,hF,?_⟩
  exact diagonal_eq_of_regular_section (compact s).incl (tangent s) T.sectionMap
    T.sectionMap_mem tangent_stable x (T.regular_section x hx he) f F hf
    (fun A ↦ hF ((compact s).incl A)) hφ

end UnitarySection

end ClassicalFPP
