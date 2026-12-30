import ClassicalFPP.SectionFourCentralOrdinaryLowestMultiplicity
import ClassicalFPP.SectionFourLemma44Statement
import ClassicalFPP.OrdinaryOuterCompactTangent
import ClassicalFPP.SectionFourMovingSignEvaluation

/-! The lowest compact multiplicity throughout the prescribed ordinary family. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hpos : 0 < s)
    (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs

local notation "G₀" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "J₀" => centralOriginalInductionGeometry s hs hpos η hη hlen hform
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η

/-- The actual lowest type of the central normal form occurs once in the
prescribed ordinary induction at every continuous parameter. -/
theorem centralOrdinaryLowestMultiplicityOne
    (J : OrdinaryInduction.SRV.InductionGeometry (G₀) O T)
    (hJ : (J₀).SameCompactRestrictions J)
    (Z : Representations.{0} J.leviPair)
    {π : Fin s → (G₀).levi →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line) (L : Fin b ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization (P := J.leviPair) Z (fun _ : Fin s ↦ 2)
      π (γ) (centralOrdinarySubsetSign s hs Sᶜ))
    (δ : CompactType A₀)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) :
    OrdinaryInduction.SRV.InductionGeometry.HasOuterCompactMultiplicityOne J Z δ.action := by
  have hδ₀ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦
        ((if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 : ℤ) : ℂ))) := by
    simpa only [hform] using hδ
  have hA := compactCoordinateAlgebraicPointsSeparate r
  have hspan := centralOrdinaryParabolic_tangent_sum hs hpos η hη hlen hform J
  exact OrdinaryInduction.SRV.InductionGeometry.hasOuterCompactMultiplicityOne_of_inducing
    J hA hspan (φ) hJ.2.2.1 Z δ.action
    (centralOrdinaryLowestInducing_finrank_eq_one hs S L Z₀ δ hlen.symm hδ₀)

end ClassicalFPP.SectionFour
