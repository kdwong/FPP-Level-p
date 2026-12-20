import ClassicalFPP.SectionFourTrivialRelativeWallNormalization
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
set_option maxHeartbeats 850000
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

/-- The inclusion of the split wall Levi Lie algebra into its parabolic Lie algebra. -/
def splitWallOuterInclusion (y : Fin n → ℝ) : l y →ₗ⁅ℂ⁆ p y :=
  LieSubalgebra.inclusion (lemma47OriginalSplitLevi_le_parabolic n y)

private theorem splitWallOuterInclusion_adjoint (y : Fin n → ℝ) :
    ((splitWallOuterInclusion y).toLinearMap.rTensor (B y)).comp (L y).adjoint.coact =
      (P y).adjoint.coact.comp (splitWallOuterInclusion y).toLinearMap := by
  let f := (splitWallOuterInclusion y).toLinearMap
  let k := (p y).incl.toLinearMap
  have cancel {C V W U : Type} [AddCommGroup C] [Module ℂ C] [Module.Flat ℂ C]
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      [AddCommGroup U] [Module ℂ U]
      (f' : V →ₗ[ℂ] W) (k' : W →ₗ[ℂ] U) (hk : Function.Injective k')
      (v : V →ₗ[ℂ] V ⊗[ℂ] C) (w : W →ₗ[ℂ] W ⊗[ℂ] C) (u : U →ₗ[ℂ] U ⊗[ℂ] C)
      (hv : ((k'.comp f').rTensor C).comp v = u.comp (k'.comp f'))
      (hw : (k'.rTensor C).comp w = u.comp k') :
      (f'.rTensor C).comp v = w.comp f' := by
    apply LinearMap.ext
    intro z
    apply Module.Flat.rTensor_preserves_injective_linearMap k' hk
    have h₁ := LinearMap.congr_fun hv z
    have h₂ := LinearMap.congr_fun hw (f' z)
    simp only [LinearMap.comp_apply, LinearMap.rTensor_comp_apply] at h₁ h₂ ⊢
    exact h₁.trans h₂.symm
  have hcomp : k.comp f = (l y).incl.toLinearMap := by
    apply LinearMap.ext
    intro X
    rfl
  have hLevi : ((k.comp f).rTensor (B y)).comp (L y).adjoint.coact =
      (P₀ y).adjoint.coact.comp (k.comp f) := by
    rw [hcomp]
    exact lemma47SplitLeviPair_adjoint y
  exact cancel (C := B y) (V := l y) (W := p y) (U := g) f k Subtype.val_injective
    (L y).adjoint.coact (P y).adjoint.coact (P₀ y).adjoint.coact
    hLevi (lemma47SplitParabolicPair_adjoint y)

/-- Restriction to the wall Levi removes the outer parabolic
half-density. This character has trivial compact value. -/
def lemma47SplitWallOuterHalfDensityInverse (y : Fin n → ℝ) : PairCharacter (L y) :=
  let χ := (lemma47SplitNormalizedData y).halfDensity.pullbackAlong
    (splitWallOuterInclusion y) rfl (splitWallOuterInclusion_adjoint y)
  OrdinaryInduction.trivialCompactScale (L y) χ (lemma47Split_halfDensity_tangent_zero y) (-1)

theorem lemma47SplitWallOuterHalfDensityInverse_differential (y : Fin n → ℝ) (X : l y) :
    (lemma47SplitWallOuterHalfDensityInverse y).differential X =
      -(lemma47SplitNormalizedData y).halfDensity.differential (splitWallOuterInclusion y X) := by
  change (-1 : ℂ) * (lemma47SplitNormalizedData y).halfDensity.differential
    (splitWallOuterInclusion y X) = _
  rw [neg_one_mul]

include hφ hBx in
theorem lemma47SplitWallParabolicInclusion_tangent :
    (inc).comp (Pᵣ).inclusion = (P x).inclusion := by
  apply LieHom.ext
  intro T
  apply Subtype.ext
  exact splitWallLevi_tangent x y φ hφ T

end ClassicalFPP.SectionFour
