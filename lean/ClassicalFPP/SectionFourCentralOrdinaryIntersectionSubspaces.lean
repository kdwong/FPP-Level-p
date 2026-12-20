import ClassicalFPP.SectionFourCentralOrdinaryCommonSubspaces
import ClassicalFPP.RationalInvariantCentralizerIntersection

/-! The two actual intersection parabolics under the full common compact
stabilizer. -/

noncomputable section
open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ClassicalFPP.SectionFour

variable {n : ℕ} (s : ℕ) (hs : 2 * s ≤ n) {j b : ℕ}
    (hpos : 0 < s) (μ : Fin n → ℤ) (hμ : Antitone μ)
    (hlen : 2 * s + j + b = n)
    (hform : ∀ i, μ i =
      if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "A" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs μ
local notation "P" => centralOriginalCommonAmbientPair s hs μ

/-- The intersection of the ordinary parabolic with the original
content Levi, carrying the full common compact rational action. -/
def centralOriginalCommonInnerParabolicSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ A g :=
  RationalComodule.invariantCentralizerIntersection (P).adjoint
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    (centralOriginalCommonOrdinaryParabolicSubcomodule s hs hpos μ hμ hlen hform)
    (originalNativeParameterElement n (signedContent μ))
    (centralOriginalCommonAdjoint_fixes_grading s hs μ)

/-- The intersection of the original theta-stable parabolic with the
ordinary Levi, carrying the same full compact rational action. -/
def centralOriginalCommonCartanParabolicSubcomodule :
    letI := (P).adjoint
    TauCeti.Subcomodule ℂ A g :=
  RationalComodule.invariantCentralizerIntersection (P).adjoint
    (centralOriginalCommonAdjoint_preservesBracket s hs μ)
    (centralOriginalCommonContentParabolicSubcomodule s hs μ)
    (centralRegularComplexSplit s hs)
    (centralOriginalCommonAdjoint_fixes_split s hs μ)

/-- The rational inner parabolic has exactly the prescribed intersection
of the ordinary root parabolic and the original content Levi as carrier. -/
theorem centralOriginalCommonInnerParabolicSubcomodule_carrier :
    letI := (P).adjoint
    (centralOriginalCommonInnerParabolicSubcomodule
      s hs hpos μ hμ hlen hform).toSubmodule =
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule ⊓
        (originalContentParabolic n μ hμ
          (central_signedContent_ne_zero s hpos μ hlen hform)).l.toSubmodule := by
  letI := (P).adjoint
  let S := centralOriginalCommonOrdinaryParabolicSubcomodule s hs hpos μ hμ hlen hform
  let Z := originalNativeParameterElement n (signedContent μ)
  have hS : S.toSubmodule =
      (centralOriginalOrdinaryParabolic s hs hpos μ hμ hlen hform).toSubmodule :=
    centralOriginalCommonOrdinaryParabolicSubcomodule_carrier
      s hs hpos μ hμ hlen hform
  calc
    (centralOriginalCommonInnerParabolicSubcomodule
        s hs hpos μ hμ hlen hform).toSubmodule =
        S.toSubmodule ⊓ (LieAlgebra.ad ℂ g Z).ker :=
      RationalComodule.invariantCentralizerIntersection_toSubmodule
        (P).adjoint (centralOriginalCommonAdjoint_preservesBracket s hs μ)
        S Z (centralOriginalCommonAdjoint_fixes_grading s hs μ)
    _ = _ := by
      rw [hS]
      congr 1
      ext X
      exact originalContentGrading_centralizer μ X

/-- The rational compact-Cartan parabolic has exactly the prescribed
intersection of the theta-stable parabolic and ordinary Levi as carrier. -/
theorem centralOriginalCommonCartanParabolicSubcomodule_carrier :
    letI := (P).adjoint
    (centralOriginalCommonCartanParabolicSubcomodule s hs μ).toSubmodule =
      (originalContentParabolic n μ hμ
        (central_signedContent_ne_zero s hpos μ hlen hform)).q.toSubmodule ⊓
      (centralOriginalCartanGeometry s hs hpos μ hμ hlen hform).levi.toSubmodule := by
  letI := (P).adjoint
  let S := centralOriginalCommonContentParabolicSubcomodule s hs μ
  let Y := centralRegularComplexSplit s hs
  have hS : S.toSubmodule =
      (originalContentParabolic n μ hμ
        (central_signedContent_ne_zero s hpos μ hlen hform)).q.toSubmodule :=
    centralOriginalCommonContentParabolicSubcomodule_carrier
      s hs hpos μ hμ hlen hform
  calc
    (centralOriginalCommonCartanParabolicSubcomodule s hs μ).toSubmodule =
        S.toSubmodule ⊓ (LieAlgebra.ad ℂ g Y).ker :=
      RationalComodule.invariantCentralizerIntersection_toSubmodule
        (P).adjoint (centralOriginalCommonAdjoint_preservesBracket s hs μ)
        S Y (centralOriginalCommonAdjoint_fixes_split s hs μ)
    _ = _ := by
      rw [hS]
      rfl

end ClassicalFPP.SectionFour
