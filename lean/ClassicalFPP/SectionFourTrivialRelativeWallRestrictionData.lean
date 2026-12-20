import ClassicalFPP.SectionFourTrivialRelativeWallOuterDensity
import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.PairCharacterPullbackSum
import ClassicalFPP.OrdinaryAlgebraicCharacterTwist

noncomputable section

open LieAlgebra TauCeti.Comodule Langlands.RealCoveringGroups Representation WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 450000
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

include hφ in
theorem lemma47SplitWallRestriction_coordinate :
    φ.toCoalgHom.toLinearMap.comp (r y).toCoalgHom.toLinearMap = (r x).toCoalgHom.toLinearMap := by
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun hφ z

theorem lemma47SplitWallRestriction_lieInclusion :
    (p x).incl.comp inc = (wallIncl).comp (D).incl := by
  apply LieHom.ext
  intro X
  rfl

include hφ hBx hxy in
theorem lemma47SplitWallRestriction_projection :
    (Std).parabolicData.projection.comp inc = (RelStd).parabolicData.projection := by
  apply LieHom.ext
  intro X
  rfl

include hφ hBx hxy in
/-- The local inducing differential is the fine inducing differential
with the outer half-density removed. -/
theorem lemma47SplitWallRestriction_differential (χ : PairCharacter (P x)) :
    let ξ := χ.pullbackAlong inc (lemma47SplitWallParabolicInclusion_tangent x y φ hφ hBx)
      (lemma47SplitWallParabolicInclusion_adjoint x y φ hφ hBx)
    let ψ := lemma47SplitWallOuterHalfDensityInverse y
    ∀ X : D, (RelStd).halfDensity.differential X + ξ.differential X =
      (Std).halfDensity.differential (inc X) + χ.differential (inc X) + ψ.differential X.val := by
  intro ξ ψ X
  let relative := (RelStd).halfDensity.differential X
  let outer := (lemma47SplitNormalizedData y).halfDensity.differential
    (splitWallOuterInclusion y X.val)
  let fine := (Std).halfDensity.differential (inc X)
  let parameter := χ.differential (inc X)
  let shift := ψ.differential X.val
  have hDensity : relative + outer = fine :=
    lemma47SplitWallNormalizedData_halfDensity x y φ hφ hBx hxy X
  have hShift : shift = -outer :=
    lemma47SplitWallOuterHalfDensityInverse_differential y X.val
  change relative + parameter = fine + parameter + shift
  calc
    relative + parameter = (relative + outer) + parameter + (-outer) := by abel
    _ = fine + parameter + shift :=
      congrArg₂ (fun (a b : ℂ) ↦ a + parameter + b) hDensity hShift.symm

end ClassicalFPP.SectionFour
