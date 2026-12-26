import ClassicalFPP.SectionFiveQuaternionicGradedLevi
import ClassicalFPP.RootGradedLeviProjectionProperties

/-! The Levi projection for a quaternionic diagonal grading. -/

noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct

namespace ClassicalFPP.SectionFive

private def comapLieEquiv {L₁ L₂ : Type*}
    [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂]
    (e : L₁ ≃ₗ⁅ℂ⁆ L₂) (K : LieSubalgebra ℂ L₂) :
    K.comap e.toLieHom ≃ₗ⁅ℂ⁆ K where
  toFun x := ⟨e x, x.property⟩
  invFun y := ⟨e.symm y, by
    change e (e.symm (y : L₂)) ∈ K
    simpa using y.property⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv y := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; exact e.map_add x y
  map_smul' c x := by apply Subtype.ext; exact e.map_smul c x
  map_lie' := by
    intro x y
    apply Subtype.ext
    change e ⁅(x : L₁), (y : L₁)⁆ = ⁅e (x : L₁), e (y : L₁)⁆
    exact e.map_lie _ _

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "h" => minusculeCartan (I := I)
variable (ε : I → ℝ) (hε : ∀ i, ε i * ε i = 1)
local notation "g₀" => quaternionicSymplecticRealLie ε
local notation "E" => quaternionicSymplecticComplexification ε hε

def gradedParabolicEquiv (a : I → ℝ) :
    quaternionicGradedParabolic ε hε a ≃ₗ⁅ℂ⁆
      nonnegativeRootSubalgebra h (symplecticDiagonalParameter a) :=
  comapLieEquiv E _

def gradedLeviEquiv (a : I → ℝ) :
    quaternionicGradedLevi ε hε a ≃ₗ⁅ℂ⁆
      zeroRealRootSubalgebra h (symplecticDiagonalParameter a) :=
  comapLieEquiv E _

/-- Projection from the quaternionic parabolic to its zero-grade Levi. -/
def quaternionicGradedLeviProjection (a : I → ℝ) :
    quaternionicGradedParabolic ε hε a →ₗ⁅ℂ⁆
      quaternionicGradedLevi ε hε a :=
  (gradedLeviEquiv ε hε a).symm.toLieHom.comp
    ((nonnegativeRootLeviProjection h (symplecticDiagonalParameter a)).comp
      (gradedParabolicEquiv ε hε a).toLieHom)

end ClassicalFPP.SectionFive
