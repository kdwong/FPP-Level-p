import ClassicalFPP.SectionFourTrivialPrescribedFineCoefficients
import ClassicalFPP.SectionFourTrivialAssociatedParameters
import ClassicalFPP.SectionFourTrivialCompactPicture
import ClassicalFPP.SectionFourLemma47SplitPointSeparation

noncomputable section

set_option quotPrecheck false

open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace ClassicalFPP.SectionFour

variable {n m R j b : ℕ}

local notation "J" => Lemma47SplitBlock R j b
local notation "I" => @lemma47SplitBlockAxes R j b
local notation "Ax" => Fin n ⊕ Fin n
local notation:max "w" a:arg i:arg =>
  OrdinaryInduction.splitDiagonalWeights (R := ℝ) a i
local notation "A" => ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P" => originalSymplecticCartanPair n

private local instance (s : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_sp
private local instance (s : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin s) ℝ) := isKilling_complexification

variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
    (g : Lemma47SplitBlock R j b → ℝ)
    (hg : ∀ j, 0 < g j) (hi : Function.Injective g) (S : Finset (Fin b))

local notation:max "originalFlag" frame:arg grades:arg =>
  (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) frame grades)
local notation:max "movingAxes" frame:arg lines:arg =>
  (Finset.map (plateauTrivialLineAxis frame) lines)
local notation:max "stageIndex" frame:arg grades:arg lines:arg =>
  (Option (Fin ((complementaryWallTimes (originalFlag frame grades) (movingAxes frame lines)).card + 1)))
local notation:max "Refines" frame:arg grades:arg lines:arg =>
  (∀ a₁ a₂ : Ax,
    w (trivialLineMovingGrading (movingAxes frame lines)) a₁ <
      w (trivialLineMovingGrading (movingAxes frame lines)) a₂ →
        w (originalFlag frame grades) a₁ < w (originalFlag frame grades) a₂)

include hg hi in
/-- Fix the coefficient on each fine stage of the actual complementary
sequence. The value at the original stage is the original coefficient. -/
def prescribedFineCoefficient
    (s : ComplementaryWallSequence (originalFlag e g) (movingAxes e S))
    (href : Refines e g S) (Z : Representations.{0} (L (originalFlag e g))) :
    ∀ p : stageIndex e g S, AssociatedFineCoefficient e g (prescribedComplementaryFlags e g S s p)
      (prescribedComplementaryFlags_associated e g S s href p) Z
  | none => by
      change AssociatedFineCoefficient e g (originalFlag e g) (fun _ _ ↦ Iff.rfl) Z
      refine ⟨Z, BialgEquiv.refl ℂ (B (originalFlag e g)), LinearEquiv.refl ℂ Z.V,
        BialgHom.id_comp _, fun _ _ ↦ rfl, ?_⟩
      change Z.coact.comp LinearMap.id = (TensorProduct.map LinearMap.id LinearMap.id).comp Z.coact
      rw [TensorProduct.map_id, LinearMap.comp_id, LinearMap.id_comp]
  | some stage => Classical.choice (by
      let hstage := prescribedComplementaryFlags_associated
        (n := n) (m := m) (R := R) (j := j) (b := b) e g S s href (.some stage)
      change Nonempty (AssociatedFineCoefficient e g (s.descendingFlag stage) hstage Z)
      have hB := lemma47SplitCompactAlgebraicPointsSeparate (R := R) (j := j) (b := b) (m := m) e g hg hi
      obtain ⟨q, Z', F, hq, hF, hco⟩ := exists_lemma47AssociatedInducingCoefficient
        (originalFlag e g) (s.descendingFlag stage) hstage hB Z
      exact ⟨⟨Z', q, F, hq, hF, hco⟩⟩)

end ClassicalFPP.SectionFour
