import ClassicalFPP.RootSpaceTransportComplex
import ClassicalFPP.SectionFiveQuaternionicFullCartan

/-! Transport of root spaces from the original quaternionic full Cartan. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε
local notation "h" => minusculeCartan (I := I)

def quaternionicFullCartanEquiv : quaternionicFullCartan ε hε ≃ₗ⁅ℂ⁆ h :=
  (E).ofSubalgebras (quaternionicFullCartan ε hε) h
    (quaternionicFullCartan_map ε hε)

theorem quaternionicFullCartanEquiv_parameter (a : I → ℝ) :
    quaternionicFullCartanEquiv ε hε (quaternionicFullCartanParameter ε hε a) =
      symplecticDiagonalParameter a := by
  apply Subtype.ext
  exact quaternionicDiagonalGrading_matrix ε hε a

theorem quaternionicRootSpace_mem_iff (χ : h → ℂ) (Y : ℂ ⊗[ℝ] g₀) :
    Y ∈ rootSpace (quaternionicFullCartan ε hε)
      (fun X ↦ χ (quaternionicFullCartanEquiv ε hε X)) ↔
    (E) Y ∈ rootSpace h χ :=
  rootSpace_mem_iff_of_complex_lieEquiv (E)
    (quaternionicFullCartan ε hε) h
    (quaternionicFullCartan_map ε hε) χ Y

end ClassicalFPP.SectionFive
