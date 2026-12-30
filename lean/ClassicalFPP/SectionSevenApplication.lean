import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionSevenCases

/-! The two applications to the signed coordinates. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.SectionFive (ResidualPosition minusculeShift)
open ClassicalFPP.SectionSix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3000
namespace ClassicalFPP.SectionSeven

attribute [local instance 100] LieRing.ofAssociativeRing
variable {a b ε δ : ℕ} {α : Weight a} {β : Weight b}
  {A₀ g : Type} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g] [LieAlgebra ℝ g]
  [FiniteDimensional ℝ g] [IsSemisimple ℝ g] [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P₀ : CartanPair A₀ g} [ρP₀ : P₀.pairCoordinates.Presentation] {D : CompactWeightData P₀} {X : HC.{0} ρP₀.pair}
  {e : Basis (Fin a ⊕ Fin b) ℂ (Dual ℂ D.h)} {μ : CompactType A₀}
  {h23 : ABPTV.Theorem23Statement P₀}
  {v : FullIndex a b ε δ → ℝ}

variable (hr : RealRows e) (rule : SpinVectorRule e ε δ)
    (hα : Antitone α) (hβ : Antitone β)
    (hμ : D.IsHighestWeight μ (spinRows e α β))
    (hlow : D.IsLowest (ABPTV.inCoordinates ρP₀ X).coaction μ)
    (H : ABPTV.InvariantHermitianForm ρP₀ X) (hH : H.Nondegenerate)

include hr rule hα hβ hμ hlow hH

theorem apply_whole (R : MinimalInduction e X μ h23 α β ε δ v)
    (M : let D' := lines ((ε + δ) % 2) (contents α β ε δ) v
      ∃ I, LineMotion D'.d D'.x I) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X) := by
  obtain ⟨I, hI⟩ := M
  exact minimal_transfer hr rule hα hβ hμ hlow H hH hI (R I hI)

theorem apply_selected (order : ε ≤ δ) (hd : δ ≤ 1)
    (chains : PositiveFactors e X μ h23 α β ε δ v)
    (minimal : MinimalInduction e X μ h23 α β ε δ v)
    (planes : ExceptionalInduction e X μ h23 α β ε δ v)
    (params : Nonempty (FullIndex a b ε δ) ∧
      (lines ((ε + δ) % 2) (contents α β ε δ) v).SplitZero ∧
      IntegralDatum.Violation ((ε + δ) % 2) v ∧
      ¬ IntegralDatum.Separated (contents α β ε δ) v) :
    IndefiniteOn H.toForm (ABPTV.firstLevel ρP₀ D X) := by
  let _ := params.1
  exact spin_cases hr rule hα hβ hμ hlow H hH order hd params.2.1 params.2.2.1
    params.2.2.2 chains minimal planes

end ClassicalFPP.SectionSeven
