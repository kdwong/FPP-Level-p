import ClassicalFPP.SectionFiveQuaternionicOrdinaryStandardModule
import ClassicalFPP.OrdinaryCompactOccurrence
import ClassicalFPP.SectionFiveQuaternionicOrdinaryRestriction
import ClassicalFPP.RationalComoduleHomModule

/-! Actual compact occurrence and the ordinary inducing coefficient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionSix TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 200000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFive

attribute [local irreducible] quaternionicLieCentralizerHopfIdeal

variable (s m : ℕ)
local notation "ε" => signaturePlaneSign (Fin (s + m)) (Fin s)
local notation "P" => originalQuaternionicSymplecticCartanPair (s + m) s
local notation "A" => quaternionicCompactProductCoordinateAlgebra (s + m) s
local notation "d" => quaternionicResidualRegularParameters s
local notation "H" => (1 : ℂ) ⊗ₜ[ℝ] quaternionicResidualSplitElement s m d
local notation "B" => quaternionicResidualOrdinaryCompactCoordinates s m d
local notation "r" => (quaternionicLieCentralizerRestriction (s + m) s H).hom
local notation "N" => quaternionicResidualOrdinaryNormalizedData s m d
local notation "Z" lam => quaternionicResidualOrdinarySymmetricCoefficient s m lam
local notation "c" δ => corestrictRationalComodule (r).toCoalgHom (δ).action
private local instance : IsKilling ℝ (quaternionicSymplecticRealLie ε) :=
  quaternionicSymplecticRealLie_isKilling ε (signaturePlaneSign_square _ _)
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie ε) := isKilling_complexification
private local instance : CommRing B := inferInstance
private local instance : Algebra ℂ B := inferInstance
private local instance : Module ℂ B := Algebra.toModule
private local instance : HopfAlgebra ℂ B := inferInstance

attribute [local irreducible] quaternionicResidualOrdinaryNormalizedData
attribute [local irreducible] quaternionicResidualOrdinaryStandardModule
set_option allowUnsafeReducibility true in
attribute [local irreducible] quaternionicResidualOrdinaryLevi

/-- For every compact type and every continuous parameter, actual ordinary
occurrence is equivalent to a nonzero rational map to the fixed coefficient. -/
theorem quaternionicResidualOrdinaryStandardModule_occurs_iff
    (δ : CompactType A) (lam : Weight s) (x : Fin s → ℝ) :
    let S := quaternionicResidualOrdinaryStandardModule s m lam x
    let Z₀ := Z lam
    δ.Occurs S.coaction ↔
      ∃ f : homModule («A» := B) (V := Fin δ.dim → ℂ) (W := Z₀.V)
        (c δ) Z₀.coaction, f ≠ 0 := by
  intro S Z₀
  let target (f : (ℂ ⊗[ℝ] A) →ₐc[ℂ] B) : Prop :=
    ∃ g : homModule («A» := B) (V := Fin δ.dim → ℂ) (W := Z₀.V)
      (corestrictRationalComodule f.toCoalgHom δ.action) Z₀.coaction,
      g ≠ 0
  let χ := quaternionicResidualOrdinaryStandardParameters s m lam x
  let S₀ := ((N).parameterFunctor χ (P).preservesBracket).obj Z₀
  have hS : S = S₀ := by
    change quaternionicResidualOrdinaryStandardModule s m lam x = S₀
    unfold quaternionicResidualOrdinaryStandardModule
    rfl
  let occurrence (M : GKModule (P).pairCoordinates) : Prop :=
    δ.Occurs M.coaction ↔ target (N).parabolicData.compact.coordinate
  have h₀ : occurrence S₀ :=
    (N).parameterEvaluation_nonzero_iff (P).preservesBracket χ
      (quaternionicResidualOrdinaryStandardParameters_value s m lam x) Z₀ δ.action
      (quaternionicResidualOrdinaryParameterEvaluation_bijective s m d χ Z₀ δ.action)
  have h : δ.Occurs S.coaction ↔
      target (N).parabolicData.compact.coordinate :=
    (congrArg occurrence hS).mpr h₀
  exact h.trans (Iff.of_eq (congrArg target
    (quaternionicResidualOrdinaryNormalizedData_compact_coordinate s m d)))

end ClassicalFPP.SectionFive
