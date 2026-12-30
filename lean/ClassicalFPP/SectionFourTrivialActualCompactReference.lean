import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.NormalizedCompactReference

noncomputable section

set_option quotPrecheck false

open WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private local instance referenceRealKilling (n : ℕ) :
    LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance referenceComplexKilling (n : ℕ) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] C
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "s" => complexPointHom C
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀

variable {m R l b : ℕ}
variable (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R l b) ≃ Fin n)
  (d : Lemma47SplitBlock R l b → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)

set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

set_option maxHeartbeats 190000 in
include e d hd he in
/-- The actual enlarged standard family has a fixed positive compact
reference form for which the Lie action in every real moving direction
has symmetric linear part. -/
theorem plateauTrivialLine_algebraic_compact_reference
    (D : Finset (Fin b)) (t : Lemma47SplitBlock R l b → ℂ)
    (Z : Representations.{0} (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d))) :
    let w := lemma47SplitAxis (@lemma47SplitBlockAxes R l b) e d
    let N := lemma47SplitNormalizedData w
    let χ := lemma47SplitDeterminantParameters w d
    let t' := fun v ↦ plateauTrivialLineParameters D t v
    HasOriginalCompactReference (n := n)
      ((N.parameterFunctor (χ t) (P).preservesBracket).obj Z)
      (fun v ↦ (N.parameterFunctor (χ (t' v)) (P).preservesBracket).obj Z)
      (N.parameterEvaluation (P).preservesBracket (χ t) Z)
      (fun v ↦ N.parameterEvaluation (P).preservesBracket (χ (t' v)) Z) := by
  intro w N χ t'
  let E := D.map (plateauTrivialLineAxis e)
  let ψ : ℂ → PairCharacter N.parabolicData.parabolicPair := fun v ↦ χ (t' v)
  have hAffine := plateauTrivialLine_affine_algebraic_action e d hd he D t Z
  have hspan := lemma47_original_parabolic_compact_tangent_span n w
  let result := hasNormalizedCompactReference_of_affine N Z (χ t) ψ E hAffine hspan
  exact result

end ClassicalFPP.SectionFour
