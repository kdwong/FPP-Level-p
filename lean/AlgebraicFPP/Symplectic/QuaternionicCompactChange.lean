import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.CompactChamberComparison
import ClassicalFPP.SectionFiveQuaternionicKnappSteinInput
import ClassicalFPP.SectionFiveQuaternionicDeformationCompactPicture

/-! Compact variation and the exchange at the zero character. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] quaternionicLieCentralizerHopfIdeal
  quaternionicResidualOrdinaryNormalizedData quaternionicResidualOrdinarySymmetricCoefficient

variable (s m : ℕ)

local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "g₀" => quaternionicSymplecticRealLie ε
private local instance : IsKilling ℝ g₀ := quaternionicSymplecticRealLie_isKilling ε
  (signaturePlaneSign_square (Fin (s + m)) (Fin s))
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] g₀) := isKilling_complexification

private theorem forgetEvaluation {V : Type*} {p q : V → Prop}
    (h : ∃ v, p v ∧ q v) : ∃ v, p v :=
  h.imp fun _ hv ↦ hv.1

set_option allowUnsafeReducibility true in
attribute [local reducible] CartanPair.ParameterCompactEquiv

abbrev quaternionic_compact_change (lam : Fin s → ℕ) (x y : Fin s → ℝ) :=
  forgetEvaluation (quaternionicResidualOrdinaryStandardModule_exists_compactEquiv s m lam x y)

theorem quaternionic_zero_exchange (h : QuaternionicStandardIntertwinersStatement.{0})
    (lam : Fin s → ℕ) (a b : QuaternionicOrdinaryChamber s) :
    let T := quaternionicChamberStandardFamily s m lam (fun _ : Unit ↦ 0) ()
    Nonempty (T a ≅ T b) := by
  intro T
  let y : Unit → Fin s → ℝ := fun _ ↦ 0
  obtain ⟨F, hforward, _⟩ := h s m lam y
  have hr (i j : QuaternionicOrdinaryChamber s) : F.regular () i j := by
    apply hforward
    intro u w _ _
    cases u <;> cases w <;> simp [y, OrdinaryInduction.splitDiagonalWeights]
  exact ⟨F.exchangeIso () a b (hr a b) (hr b a)⟩

end ClassicalFPP.SectionFive
