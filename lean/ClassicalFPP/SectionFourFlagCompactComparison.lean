import ClassicalFPP.SplitFlagKnappSteinComposition
import ClassicalFPP.SectionFourSplitFlagEvaluation
import ClassicalFPP.SectionFourZeroSignFlagInduction

/-! Compact comparison on the line and mixed flags of Proposition 4.5. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.AlgebraicKnappSteinFamily
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {V I : Type}
local notation "P" => originalSymplecticCartanPair n
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin n)

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option allowUnsafeReducibility true in
attribute [local reducible] zeroSignFlagPrincipal

section Lines

variable (S : Finset (Fin n)) (ν : V → Module.Dual ℂ (Fin n → ℂ))
local notation "Z" => centralSubsetSignModule S
local notation "Flag" => {a : Fin n → ℝ // Function.Injective (w a)}
local notation "d" => (fun a : Flag ↦ w a.val)
local notation "u" => (fun v ↦ w (fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate (ν v) i).re))
local notation "X" => (fun v (a : Flag) ↦ zeroSignFlagPrincipal a.val a.property Z (ν v))
local notation "ε" => (fun v (a : Flag) ↦
  (zeroSignFlagNormalizedData a.val).parameterEvaluation (P).preservesBracket
    (zeroSignFlagParameter a.val a.property (ν v)) Z)

/-- The compact comparisons on all regular signed flags follow from those
on pairs which admit no intermediate flag with fewer crossings. -/
theorem zeroSignFlag_compactInvariant_of_steps (F : AlgebraicKnappSteinFamily X)
    (reg : ∀ v a b, F.regular v a b ↔ InPositiveCone d u v a b)
    (step : ∀ a b, NoIntermediate d a b → CompactComparison d u F ε a b) :
    F.CompactInvariantOfCrossedParameters d u ε := by
  refine compactInvariant_of_intermediate d u F ε reg ?_ step
  intro v v' a
  exact (zeroSignFlagPrincipal_compactEquiv a.val a.property Z (ν v) (ν v')).imp
    (fun _ hj ↦ hj.2)

end Lines

section Mixed

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    (d : I → Fin n → ℝ) (u : V → Fin n → ℝ)
    (Z : ∀ a, Representations.{0} (lemma47SplitLeviPair (d a)))
    (j : ∀ a, (Z a).V →ₗ[ℂ] W) (φ : V → I → ℝ → ℂ)
local notation "grades" => (fun a ↦ w (d a))
local notation "parameters" => (fun v ↦ w (u v))
local notation "X" => (fun v a ↦
  ((lemma47SplitNormalizedData (d a)).parameterFunctor (zeroPrincipalStageParameter (d a) (φ v a))
    (P).preservesBracket).obj (Z a))
local notation "ε" => (fun v a ↦ (j a).comp
  ((lemma47SplitNormalizedData (d a)).parameterEvaluation (P).preservesBracket
    (zeroPrincipalStageParameter (d a) (φ v a)) (Z a)))

/-- The same comparison holds for the discrete-plane coefficients, with
their respective inducing evaluations expressed in the fixed space W. -/
theorem mixedSplitFlag_compactInvariant_of_steps (F : AlgebraicKnappSteinFamily X)
    (reg : ∀ v a b, F.regular v a b ↔ InPositiveCone grades parameters v a b)
    (step : ∀ a b, NoIntermediate grades a b → CompactComparison grades parameters F ε a b) :
    F.CompactInvariantOfCrossedParameters grades parameters ε := by
  refine compactInvariant_of_intermediate grades parameters F ε reg ?_ step
  intro v v' a
  exact (splitFlag_compactEquiv (d a) (Z a)
    (zeroPrincipalStageParameter (d a) (φ v a))
    (zeroPrincipalStageParameter (d a) (φ v' a)) rfl rfl).imp
      (fun _ h ↦ fun x ↦ congrArg (j a) (h.2 x))

end Mixed

end ClassicalFPP.SectionFour
