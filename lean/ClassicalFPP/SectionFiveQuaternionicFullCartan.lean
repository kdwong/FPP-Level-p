import ClassicalFPP.SectionFiveQuaternionicDiagonalGrading
import ClassicalFPP.SectionFiveMinusculeCartan

/-! The full Cartan of the original quaternionic symplectic Lie algebra. -/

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

/-- The inverse image of the diagonal complex Cartan under the original
quaternionic complexification. -/
def quaternionicFullCartan : LieSubalgebra ℂ (ℂ ⊗[ℝ] g₀) :=
  (h).comap (E).toLieHom

theorem quaternionicFullCartan_map :
    (quaternionicFullCartan ε hε).map (E).toLieHom = h := by
  ext X
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact hY
  · intro hX
    refine ⟨(E).symm X, ?_, (E).apply_symm_apply X⟩
    change (E) ((E).symm X) ∈ h
    simpa using hX

instance quaternionicFullCartan_isCartan :
    (quaternionicFullCartan ε hε).IsCartanSubalgebra := by
  letI : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε hε
  letI : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification
  have hm := Langlands.RootData.isCartanSubalgebra_map_of_lieEquiv h (E).symm
  have he : (h).map (E).symm.toLieHom = quaternionicFullCartan ε hε := by
    ext X
    constructor
    · rintro ⟨Y, hY, hYX⟩
      change (E) X ∈ h
      change (E).symm Y = X at hYX
      rw [← hYX, (E).apply_symm_apply]
      exact hY
    · intro hX
      exact ⟨(E) X, hX, (E).symm_apply_apply X⟩
  exact he ▸ hm

def quaternionicFullCartanParameter (a : I → ℝ) :
    quaternionicFullCartan ε hε :=
  ⟨quaternionicDiagonalGrading ε hε a, by
    change (E) (quaternionicDiagonalGrading ε hε a) ∈ h
    rw [quaternionicDiagonalGrading_matrix]
    exact (symplecticDiagonalParameter a).property⟩

end ClassicalFPP.SectionFive
