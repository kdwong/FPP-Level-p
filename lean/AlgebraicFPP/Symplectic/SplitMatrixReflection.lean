import AlgebraicFPP.Symplectic.SplitMatrixAxes
import AlgebraicFPP.Symplectic.SingleMatrixSymmetry
import AlgebraicFPP.Symplectic.SplitTwoRows
import ClassicalFPP.SectionFourContentLevelUnitaryRealization

/-! The infinitesimal character on a positive level with a single
content is invariant under reflection about the translated centre. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open Langlands.HarishChandra
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

theorem original_full_cartan_abelian (n : ℕ) : IsLieAbelian (originalNativeFullCartan n) := by
  constructor
  intro X Y
  apply Subtype.ext
  apply (originalNativeSymplecticMatrixCoordinates n).lie.injective
  change (originalNativeSymplecticMatrixCoordinates n).lie ⁅X.val,Y.val⁆ =
    (originalNativeSymplecticMatrixCoordinates n).lie 0
  rw [LieEquiv.map_lie,map_zero]
  exact Subtype.ext (matrix_lie_eq_zero_of_isDiag X.property Y.property)

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "𝒞" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "K" => pairCharacterCartanShift (Q) (χ)
local notation "ψ" => originalNativeCompactWeightCoordinates n
local notation "e" => (originalNativeCartanEquiv n).toLinearMap

variable (a : ℝ) (ha : 0 < a)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ

local notation "ι" => (σ).trans (finSumFinEquiv : (Fin p ⊕ Fin q) ≃ Fin m).symm
local notation "ω" => contentTransformTwistedWeight n μ hμ F hmono hodd hs (𝒞) μ
local notation "η" => contentLocalTwistedWeight c a μ
local notation "Iₐ" => productMatrixCartanInclusion (Q) m (E) (r) rfl
local notation "A" => fun i : Fin m ↦ (originalNativeCartanEquiv n).symm ((Iₐ) (matrixDiagonalUnit m i))

theorem single_level_reflection [Nonempty (Fin m)]
    (W : Representations.{0} (Q).leviPair)
    (τ : LeviCompactType (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c))
    (hl : (𝒞).IsLeviLowest W τ (ω))
    (ξ₀ : Module.Dual ℂ (Q).C.h) (hχ : (Q).HasLeviInfinitesimalCharacter W (ξ₀ + K))
    (hc : ∀ d : UnitaryBlockDatum p q, d.IsValid → (η) = d.lowestWeight →
      ∀ k, (d.block k).content = a + contentLevelDelta c a) :
    let u := productMatrixParameterRow (Q) m (E) (r) rfl (ξ₀ + K)
    ∃ π : Equiv.Perm (Fin m), ∀ i, u (π i) = 2 * ((a + contentLevelDelta c a : ℝ) : ℂ) - u i := by
  intro u
  letI : IsLieAbelian (Q).C.h := original_full_cartan_abelian n
  obtain ⟨π,hπ⟩ := PolarRestriction.MatrixFactor.single_level
    (𝒞) (E) (A) (split_axis_matrix n μ hμ F hmono hodd hs a ha) (ι)
    (split_level_compact_entry c a ha μ hμ)
    (fun i j _ ↦ split_level_compact_unit c a ha μ hμ i j)
    W τ (ω) hl.1 hl.2.1 (ξ₀ + K) hχ
    (η) (contentLocalTwistedWeight_dominantIntegral c a ha μ hμ)
    (split_twisted_row n μ hμ F hmono hodd hs a ha) _ hc
  refine ⟨π,fun i ↦ ?_⟩
  have h := hπ i
  rw [split_axis_full, split_axis_full] at h
  exact h

end ClassicalFPP.SectionFour
