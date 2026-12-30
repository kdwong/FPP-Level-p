import ClassicalFPP.SectionFourCentralSignFunctionalLift
import ClassicalFPP.SectionFourCentralSignLowestDetection
import ClassicalFPP.SectionFourLemma44Statement

/-! Detection by the lower action for the actual prescribed ordinary induction. -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups Representation
open WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

private local instance (n : ℕ) : Module.Finite ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  inferInstance

variable {m s j b : ℕ} (hs : 2 * s ≤ m + 1) (hpos : 0 < s)
    (η : Fin (m + 1) → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = m + 1)
    (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

local notation "r" => m + 1
local notation "G" => centralOriginalCartanGeometry s hs hpos η hη hlen hform
local notation "I₀" => centralOriginalInductionGeometry s hs hpos η hη hlen hform
local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "M" => symmetricMatrices (Fin r)
local notation "γ" => fun i : Fin s ↦ centralOrdinaryPlaneIsotropicCoordinate s hs
  (centralOrdinaryPairedAxis s hs i) i.isLt
local notation "φ" => centralOriginalOrdinaryComplexRestriction s hs
local notation "lower" => ((originalNativeSymplecticMatrixCoordinates r).lie.symm.toLinearMap).comp symplecticLower

/-- If a moving line carries the sign character, the actual ordinary
induction has one family of lowest compact maps whose evaluated lower
actions differ on a fixed tensor in the detecting isotypic space. -/
theorem centralSign_ordinaryTensorDetection
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J)
    (Z : Representations.{0} J.leviPair)
    {π : Fin s → (G).levi →ₗ⁅ℂ⁆ RealPlane.planeLie}
    (S : Finset Line) (L : Fin b ≃ S)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization (P := J.leviPair) Z (fun _ : Fin s ↦ 2)
      π (γ) (centralOrdinarySubsetSign s hs Sᶜ))
    (δ τ : CompactType A₀) (hj : 0 < j)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (d : RationalRepresentation A₀ M)
    (hd : ∀ (p : K₀) B, atPoint p.ofConv d B =
      dualSymmetricCongruence ((originalNativeSymplecticMatrixCoordinates r).points p) B)
    (D : Finset Line) (q : Line) (hq : q ∈ D) (hqS : q ∉ S) :
    let U := Fin δ.dim → ℂ
    let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
    ∃ (F : U →ₗ[ℂ] Z.V) (x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action) ρ),
      J.DetectsByMatchedTensorAction Z δ.action F
        (centralMovingLineDirection hs hpos η hη hlen hform D) (lower)
        (Z₀.basis.coord (fun _ ↦ (true, 0))) x.val := by
  intro U ρ
  have hδ₀ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦
        ((if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 : ℤ) : ℂ))) := by
    simpa only [hform] using hδ
  obtain ⟨F, hF, x, hx⟩ :=
    centralSign_inducingFunctional_detected_on_lowest hs S L Z₀ δ τ hlen.symm hj hδ₀ hτ d hd D q hq hqS
  let z := centralMovingLineDirection hs hpos η hη hlen hform D
  let ψ := symmetricTraceDualEquiv (signMovingDiagonal (signOrdinaryLineAxis s hs) D)
  let ℓ := Z₀.basis.coord (fun _ ↦ (true, 0))
  have hψ : z.comp (J.splitProjection.comp (lower)) = -ψ := by
    apply LinearMap.ext
    intro B
    change z (J.splitProjection ((lower) B)) = -ψ B
    rw [show ψ B = ∑ q ∈ D, B.val (signOrdinaryLineAxis s hs q) (signOrdinaryLineAxis s hs q) from
      symmetricTraceDualEquiv_signMovingDiagonal (signOrdinaryLineAxis s hs) D B]
    exact centralMovingLineDirection_native_lower hs hpos η hη hlen hform J D B
  have hn : TensorProduct.dualDistrib ℂ M U
      ((z.comp (J.splitProjection.comp (lower))) ⊗ₜ[ℂ] (ℓ.comp F)) x.val ≠ 0 := by
    rw [hψ, TensorProduct.neg_tmul, map_neg, LinearMap.neg_apply]
    exact neg_ne_zero.mpr hx
  have hA := compactCoordinateAlgebraicPointsSeparate r
  have hspan := centralOrdinaryParabolic_tangent_sum hs hpos η hη hlen hform J
  have hz := centralMovingLineDirection_compact_zero hs hpos η hη hlen hform J D
  exact ⟨F, x, J.detectsByMatchedTensorAction_of_nonzero hA hspan Z δ.action F
    (by rw [hJ.2.2.1]; exact hF) z hz (lower) ℓ x.val hn⟩

end ClassicalFPP.SectionFour
