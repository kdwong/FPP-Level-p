import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NormalizedSkew
import AlgebraicFPP.Symplectic.SplitPositiveIntegral
import AlgebraicFPP.Symplectic.EvaluationTrace
import AlgebraicFPP.Symplectic.HermitianInduction
import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation

/-! A positive invariant Hermitian form on normalized relative induction at zero. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 120000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

variable {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
  {Q : GKCoordinates C h} [Q.Presentation]

variable {d c : Fin n → ℝ} {M : NormalizedData (lemma47SplitLeviPair c) Q}
    {χ : PairCharacter M.parabolicData.parabolicPair} {Z : Representations.{0} Q}
    (hP : EnvelopingCoaction.PreservesBracket (lemma47SplitLeviPair c).adjoint)

open CompactMultiplicity

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

/-- The zero-parameter induction has a positive invariant Hermitian
form for the original real conjugation on the coarser split Levi. -/
theorem RelativeSplitInduction.unitarizable (hR : RelativeSplitInduction d c M χ Z) :
    ((M.parameterFunctor χ hP).obj Z).IsUnitarizable (splitLeviPairConjugation c) := by
  let Γ := splitLeviPairConjugation c
  let ε := complexPointHom (lemma47SplitCompactCoordinate c)
  let X := (M.parameterFunctor χ hP).obj Z
  let ev := M.parameterEvaluation hP χ Z
  let q := M.parabolicData.parabolic
  have hsep := splitLevi_real_points_separate c
  have hfix (k : WithConv (lemma47SplitCompactCoordinate c →ₐ[ℝ] ℝ)) :
      Γ.coordinate.point (ε k) = ε k :=
    complexificationConjugation_fixed_realPoint k.ofConv
  have hq : ∀ U ∈ q, Γ.lie U ∈ q := by
    unfold q
    rw [hR.parabolic]
    exact relativeSplitParabolic_conjugate d c
  have hspan : q.toSubmodule ⊔ (L c).inclusion.range.toSubmodule = ⊤ := by
    unfold q
    rw [hR.parabolic]
    exact lemma47Split_relative_compact_span d c
  have heval := M.parameterEvaluation_orbit_separating_of_points hP Z χ ε hsep hspan
  have ht : Nonempty (TraceCoordinates (L c) q) := by
    unfold q
    rw [hR.parabolic]
    exact relativeSplit_traceCoordinates d c
  obtain ⟨t⟩ := ht
  obtain ⟨Λ, h₁, htr, hreal, hpos⟩ := exists_splitLevi_positive_integral c
  obtain ⟨b, hs, hp, ha⟩ := hR.positive_skew
  obtain ⟨hsurj, hl⟩ := hR.surjective_unimodular
  let tr := M.zero_parameter_evaluation_trace Γ hP χ Z hsurj hl hq hR.zero b ha
  let F := unitarizable_of_parabolic_trace (E := Z.V) X Γ ε hsep hfix
  exact F Λ h₁ htr hreal hpos ev b hs hp heval q t tr

end ClassicalFPP.SectionFour
