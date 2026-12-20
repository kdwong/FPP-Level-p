import ClassicalFPP.SectionFourGradedRhoTrace
import ClassicalFPP.SectionFourCoarseSelectedWeights

/-! The actual coarse nilradical and determinant affine translation. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

/-- The common central translation for the two nonzero coarse levels. -/
def coarseUnitaryDelta {n : ℕ} (s : Fin n → ℝ) : ℝ :=
  (((contentLevelIndexSet s 1).card : ℝ) + (contentLevelIndexSet s (-1)).card + 1) / 2

attribute [local instance] LieRing.ofAssociativeRing
private local instance (m : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin m) ℝ) := isKilling_sp
private local instance (m : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin m) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (hc : signedContent μ ≠ 0)
  (C : BottomLayerCartan (originalNativeCompactWeightData n)
    (coarseContentParabolic n μ hμ hc))

local notation "s" => signContentGrading (signedContent μ)
local notation "Q" => coarseContentParabolic n μ hμ hc

/-- The actual determinant differential on the fixed native compact Cartan. -/
def coarseDeterminantCartanWeight : Module.Dual ℂ (originalNativeCompactCartan n) :=
  parabolicCharacterWeight C (coarseDeterminantCharacter n (signedContent μ))

/-- The actual nilradical half-sum restricted to the fixed compact Cartan. -/
def coarseRhoUCartanRestriction : Module.Dual ℂ (originalNativeCompactCartan n) :=
  (Q).rhoU.comp C.includeCompact

local notation "κ" => coarseDeterminantCartanWeight n μ hμ hc C
local notation "ρ" => coarseRhoUCartanRestriction n μ hμ hc C
local notation "δ" => coarseUnitaryDelta s
local notation "ω" => originalNativeCompactWeight n (fun i ↦ (s i : ℂ))
local notation "ψ" => originalNativeCompactWeightCoordinates n

/-- The actual compact Cartan inclusion is the original native inclusion. -/
theorem coarseCartan_includeCompact_eq :
    C.includeCompact = (originalNativeCartanEquiv n).toLinearMap := by
  apply LinearMap.ext
  intro T
  apply Subtype.ext
  exact (C.include_eq T).trans (originalNativeCartanEquiv_include n T).symm

/-- The actual half-sum restriction in the fixed compact Cartan coordinates. -/
theorem coarseRhoU_restriction_coordinates (i : Fin n) :
    ψ (ρ) i = (gradingSign (s i) : ℂ) * ((n : ℂ) + 1 - (δ : ℂ)) := by
  change ψ ((Q).rhoU.comp C.includeCompact) i = _
  rw [coarseCartan_includeCompact_eq n μ hμ hc C]
  simpa [coarseUnitaryDelta] using coarseContent_rhoU_coordinates n μ hμ hc i

/-- The actual determinant differential minus the actual nilradical
half-sum is the prescribed common central translation. -/
theorem coarseDeterminantWeight_sub_rhoU : κ - ρ = δ • ω := by
  apply originalNativeCompactWeightCoordinates_injective n
  ext i
  change ψ κ i - ψ (ρ) i = δ • ψ (ω) i
  rw [coarseRhoU_restriction_coordinates n μ hμ hc C i]
  change ψ (parabolicCharacterWeight C (coarseDeterminantCharacter n (signedContent μ))) i -
    (gradingSign (s i) : ℂ) * ((n : ℂ) + 1 - (δ : ℂ)) = δ • ψ (ω) i
  rw [coarseDeterminantWeight_coordinates n μ hμ hc C i,
    originalNativeCompactWeight_coordinates, Complex.real_smul]
  rcases signContentGrading_values (signedContent μ) i with hi | hi | hi <;>
    rw [hi] <;> norm_num [gradingSign] <;> push_cast <;> ring

/-- The full affine identity for every complex weight of the original
compact Cartan, with the actual coarse half-sum and determinant weight. -/
theorem coarseParameter_affine_identity (Λ : Module.Dual ℂ (originalNativeCompactCartan n)) :
    (Λ - ρ) + κ = Λ + δ • ω := by
  calc
    _ = Λ + (κ - ρ) := by abel
    _ = _ := congrArg (fun η : Module.Dual ℂ (originalNativeCompactCartan n) ↦ Λ + η)
      (coarseDeterminantWeight_sub_rhoU n μ hμ hc C)

/-- Each native coordinate of the actual affine parameter translation. -/
theorem coarseParameter_affine_coordinates
    (Λ : Module.Dual ℂ (originalNativeCompactCartan n)) (i : Fin n) :
    ψ ((Λ - ρ) + κ) i = ψ Λ i + (δ : ℂ) * (s i : ℂ) := by
  rw [coarseParameter_affine_identity n μ hμ hc C Λ]
  change ψ Λ i + δ • ψ (ω) i = _
  rw [originalNativeCompactWeight_coordinates, Complex.real_smul]

/-- The positive folded row receives the common translation. -/
theorem coarseParameter_affine_top (Λ : Module.Dual ℂ (originalNativeCompactCartan n))
    (i : Fin (contentLevelIndexSet s 1).card) :
    ψ ((Λ - ρ) + κ) (contentLevelIndex s 1 i) =
      ψ Λ (contentLevelIndex s 1 i) + (δ : ℂ) := by
  rw [coarseParameter_affine_coordinates n μ hμ hc C Λ,
    contentLevelIndex_level s 1 i]
  norm_num

/-- After the native contragredient sign, the negative folded row
receives the same common translation. -/
theorem coarseParameter_affine_bottom (Λ : Module.Dual ℂ (originalNativeCompactCartan n))
    (i : Fin (contentLevelIndexSet s (-1)).card) :
    -(ψ ((Λ - ρ) + κ) (contentNegativeLevelIndex s 1 i)) =
      -(ψ Λ (contentNegativeLevelIndex s 1 i)) + (δ : ℂ) := by
  rw [coarseParameter_affine_coordinates n μ hμ hc C Λ,
    contentNegativeLevelIndex_level s 1 i]
  push_cast
  ring

/-- Every zero-content spectator coordinate is unchanged. -/
theorem coarseParameter_affine_zero
    (Λ : Module.Dual ℂ (originalNativeCompactCartan n)) (i : Fin n) (hi : s i = 0) :
    ψ ((Λ - ρ) + κ) i = ψ Λ i := by
  rw [coarseParameter_affine_coordinates n μ hμ hc C Λ i, hi]
  simp

end ClassicalFPP.SectionFour
