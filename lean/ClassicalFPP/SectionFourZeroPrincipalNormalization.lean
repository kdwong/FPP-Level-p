import ClassicalFPP.SectionFourZeroSplitPair
import ClassicalFPP.ExternalOrdinaryInduction
import ClassicalFPP.ParabolicEnvelopingAction
import ClassicalFPP.SectionFourScalarPairCharacter

/-! Ordinary half-density normalization on the actual split real minimal parabolic. -/

noncomputable section
open Matrix LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private theorem determinant_character_differential_one
    {A h : Type*} [CommRing A] [HopfAlgebra ℂ A] [LieRing h] [LieAlgebra ℂ h]
    {P : AlgebraicPair A h} (E : PairModule.{0} P) [FiniteDimensional ℂ E.V] (x : h) :
    (pairDeterminantCharacter E 1).differential x = LinearMap.trace ℂ E.V (E.action x) := by
  simp only [pairDeterminantCharacter, LinearMap.smul_apply, LinearMap.comp_apply,
    Nat.cast_one, one_smul]
  rfl

variable (r : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "B" => ZeroSignCoordinateAlgebra r
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "P₀" => (originalSymplecticCartanPair r).algebraicPair
local notation "P" => zeroSignAmbientPair r
local notation "S" => zeroSplitParabolic r
local notation "Q" => zeroSplitParabolicPair r
local notation "T" => zeroSignCartanPair r

private abbrev signAdjointModule : PairModule (P) :=
  PairModule.restrictCompact (coordinatePairRestriction (P₀) (zeroSignRestriction r))
    (PairModule.adjointModule (P₀) (originalSymplecticCartanPair r).preservesBracket
      (originalSymplecticCartanPair r).adjoint_differential)

theorem zeroSignAmbient_preservesBracket : EnvelopingCoaction.PreservesBracket (P).adjoint := by
  intro x y
  let X := signAdjointModule r
  letI := (P).adjoint
  letI := X.coaction
  letI := tensor ℂ B g X.V
  obtain ⟨F, hF⟩ := X.covariance
  have he := (F.map_coact_apply (x ⊗ₜ[ℂ] y)).symm
  change X.coaction.coact (F.toLinearMap (x ⊗ₜ[ℂ] y)) =
    F.toLinearMap.rTensor B ((tensor ℂ B g X.V).coact (x ⊗ₜ[ℂ] y)) at he
  rw [hF, tensor_coact, tensorCoact_tmul] at he
  exact he

theorem zeroSplitParabolic_preservesBracket : EnvelopingCoaction.PreservesBracket (Q).adjoint :=
  EnvelopingCoaction.preservesBracket_of_injective _ _ (zeroSignAmbient_preservesBracket r)
    (S).incl Subtype.val_injective (zeroSplitParabolicPair_adjoint r)

private theorem split_adjoint_differential (D : AlgebraicGroupLieAlgebra ℂ B) (x : S) :
    LinearMap.tensorComponent (tangentFunctional B D) ((Q).adjoint.coact x) =
      ⁅(Q).inclusion D, x⁆ := by
  have hD : tangentFunctional B D = 0 := by rw [zeroSign_tangent_eq_zero D]; rfl
  rw [hD, map_zero, LinearMap.zero_apply]
  change (0 : S) = ⁅(0 : S), x⁆
  rw [zero_lie]

/-- The actual adjoint module of `A N`, the kernel of the projection
from the minimal real parabolic to its finite compact inducing Cartan. -/
def zeroSplitAdjointModule : PairModule.{0} (Q) :=
  PairModule.adjointModule (Q) (zeroSplitParabolic_preservesBracket r) (split_adjoint_differential r)

private local instance : FiniteDimensional ℂ (zeroSplitAdjointModule r).V :=
  inferInstanceAs (FiniteDimensional ℂ S)

/-- The actual ordinary-induction geometry of the original split group.
The projection to the finite compact inducing Cartan has zero Lie algebra;
the entire solvable minimal parabolic is its adjoint kernel. -/
def zeroSplitInductionData : RelativeNormalizedInductionData (P₀) (T) where
  parabolic := S
  ambientPair := P
  compact := coordinatePairRestriction (P₀) (zeroSignRestriction r)
  parabolicPair := Q
  parabolic_inclusion := zeroSplitParabolicPair_inclusion r
  parabolic_adjoint := zeroSplitParabolicPair_adjoint r
  projection := 0
  projection_inclusion := by apply LieHom.ext; intro D; rfl
  projection_adjoint := by
    apply LinearMap.ext
    intro x
    change (0 : S →ₗ[ℂ] (Fin 0 → ℂ)).rTensor B ((Q).adjoint.coact x) =
      (0 : Fin 0 → ℂ) ⊗ₜ[ℂ] (1 : B)
    rw [LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul]
  radical := zeroSplitAdjointModule r
  radical_finite := inferInstanceAs (FiniteDimensional ℂ S)
  radicalEmbedding := (S).incl.toLinearMap
  radical_injective := Subtype.val_injective
  radical_range := by
    change LinearMap.range ((S).incl.toLinearMap) =
      ((0 : S →ₗ[ℂ] (Fin 0 → ℂ)).ker).map (S).incl.toLinearMap
    rw [LinearMap.ker_zero, Submodule.map_top]
  radical_adjoint := zeroSplitParabolicPair_adjoint r
  radical_action := fun _ _ ↦ rfl
  ambient_bracket := zeroSignAmbient_preservesBracket r

private def zeroHalfDensity : PairCharacter (Q) :=
  pairCharacterDifferentialScale (Q) (fun D ↦ zeroSign_tangent_eq_zero D)
    (pairDeterminantCharacter (zeroSplitAdjointModule r) 1) (1 / 2)

/-- Normalized ordinary induction uses the actual half adjoint trace,
with trivial compact restriction, rather than the full determinant twist
used in normalized cohomological induction. -/
def zeroOrdinaryNormalizedData : OrdinaryInduction.NormalizedData (P₀) (T) where
  parabolicData := zeroSplitInductionData r
  halfDensity := zeroHalfDensity r
  compact_trivial := rfl
  halfTrace := by
    intro x
    change (pairCharacterDifferentialScale (Q) (fun D ↦ zeroSign_tangent_eq_zero D)
      (pairDeterminantCharacter (zeroSplitAdjointModule r) 1) (1 / 2)).differential x = _
    rw [pairCharacterDifferentialScale_differential]
    congr 1
    exact determinant_character_differential_one (zeroSplitAdjointModule r) x

end ClassicalFPP.SectionFour
