import ClassicalFPP.SectionFourTrivialRelativeWallRestrictionData
import ClassicalFPP.SectionFourTrivialRelativeRestrictionPointMap

noncomputable section

open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups Representation WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K" => originalSymplecticCartanPair n
local notation "I" => Fin n ⊕ Fin n
local notation:max "wt" x:arg => OrdinaryInduction.splitDiagonalWeights (R := ℝ) x
local notation:max "p" x:arg => lemma47OriginalSplitParabolicLie n x
local notation:max "l" x:arg => lemma47OriginalSplitLeviLie n x
local notation:max "B" x:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate x)
local notation:max "r" x:arg => lemma47SplitCompactComplexRestriction x
local notation:max "P₀" x:arg => lemma47SplitAmbientPair x
local notation:max "P" x:arg => lemma47SplitParabolicPair x
local notation:max "L" x:arg => lemma47SplitLeviPair x

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private local instance (a : Fin n → ℝ) : Module.Flat ℂ (B a) :=
  @Module.Flat.of_free ℂ (B a) _ _ _ (Module.Free.of_divisionRing ℂ (B a))

variable (x y : Fin n → ℝ) (φ : (B y) →ₐc[ℂ] (B x))
  (hφ : φ.comp (r y) = r x) (hBx : AlgebraicPointsSeparate (B x))
  (hxy : ∀ i j : Fin n ⊕ Fin n, wt y i < wt y j → wt x i < wt x j)

local notation "D" => (p x).comap (l y).incl
local notation "wallIncl" => (l y).incl

local notation "inc" => lemma47SplitWallParabolicInclusion x y
local notation "Pᵣ" => lemma47SplitWallParabolicPair x y φ hφ hBx

local notation "Std" => lemma47SplitNormalizedData x
local notation "RelStd" => lemma47SplitWallNormalizedData x y φ hφ hBx hxy

include hφ hBx hxy in
/-- The normalized restriction used in the intertwining diagram has
the original evaluated compact action and the prescribed relative Lie
action. Under its inducing evaluation it is the original evaluation
on the fine standard module. -/
theorem lemma47SplitWall_exists_standardRestriction_pointMap
    (χ : PairCharacter (P x)) (hχ : (χ.value : B x) = 1)
    (Z : Representations (L x)) :
    let ξ := χ.pullbackAlong inc (lemma47SplitWallParabolicInclusion_tangent x y φ hφ hBx)
      (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx)
    let hL := lemma47SplitWallLevi_preservesBracket y
    let S := ((Std).parameterFunctor χ (K).preservesBracket).obj Z
    let T := ((RelStd).parameterFunctor ξ hL).obj Z
    let i := BialgHom.mapDomain (r y)
    let ψ := lemma47SplitWallOuterHalfDensityInverse y
    ∃ F : Representation.IntertwiningMap ((pointRepresentation S.coaction).comp i)
        (pointRepresentation T.coaction),
      ((RelStd).parameterEvaluation hL ξ Z).comp F.toLinearMap =
        (Std).parameterEvaluation (K).preservesBracket χ Z ∧
      ∀ (X : l y) (v : S.V), F (S.action X.val v + ψ.differential X • v) = T.action X (F v) := by
  intro ξ hL S T i ψ
  exact (Std).exists_parameterEvaluation_restriction_pointMap RelStd
    (K).preservesBracket hL χ ξ Z
    (lemma47SplitCompactPairRestriction y) (wallIncl) (lemma47SplitLeviPair_inclusion y)
    (lemma47SplitLeviPair_adjoint y) inc
    (lemma47SplitWallRestriction_lieInclusion x y)
    (lemma47SplitWallRestriction_projection x y φ hφ hBx hxy)
    (lemma47SplitWallRestriction_coordinate x y φ hφ)
    ψ rfl hχ hχ (lemma47SplitWallRestriction_differential x y φ hφ hBx hxy χ)

end ClassicalFPP.SectionFour
