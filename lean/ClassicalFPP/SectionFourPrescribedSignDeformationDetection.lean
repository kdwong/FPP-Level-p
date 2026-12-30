import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourCentralSignOrdinaryDetection
import ClassicalFPP.SectionFourCentralOrdinaryLowestFamily
import ClassicalFPP.OrdinaryDiscretePlaneTensorReindex

/-! Lowest multiplicity and moving sign detection for the quotient of Lemma 4.4. -/

noncomputable section
open Langlands.HarishChandra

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
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => centralOriginalOrdinaryLeviPair s hs hpos η hη hlen hform
local notation "A₀" => compactSymplecticCoordinateAlgebra r
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "Line" => centralOrdinaryLineIndices (n := r) s
local notation "M" => symmetricMatrices (Fin r)
local notation "Fib" => fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
local notation "coords" => centralLinearLeviCoordinates s hs hpos η hη hlen hform
local notation "lower" => ((originalNativeSymplecticMatrixCoordinates r).lie.symm.toLinearMap).comp symplecticLower

/-- The lowest multiplicity and the moving-sign detection belong to the
specified inducing coefficient. In particular, they apply to a parameter
and quotient already chosen by the stages comparison or the image theorem. -/
theorem centralSign_deformationDetection_of_prescribed_fibre
    (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
    (hJ : (I₀).SameCompactRestrictions J) (Z : Representations.{0} J.leviPair)
    (S : Finset Line) (hS : S.card = j)
    (Z₀ : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (P) (coords))
      (coords).compact (centralOrdinarySubsetSign s hs S))
    (δ τ : CompactType A₀)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (d : RationalRepresentation A₀ M)
    (hd : ∀ (p : K₀) B, atPoint p.ofConv d B =
      dualSymmetricCongruence ((originalNativeSymplecticMatrixCoordinates r).points p) B) :
    let U := Fin δ.dim → ℂ
    let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
    J.HasOuterCompactMultiplicityOne Z δ.action ∧
      ∀ (D : Finset Line), (∃ q ∈ D, q ∈ S) →
        ∃ (F : U →ₗ[ℂ] Z.V) (ℓ : Module.Dual ℂ Z.V)
          (x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action) ρ),
          J.DetectsByMatchedTensorAction Z δ.action F
            (centralMovingLineDirection hs hpos η hη hlen hform D) (lower) ℓ x.val := by
  classical
  intro U ρ
  let e : Fin s ≃ OrdinaryInduction.LinearLeviPlaneIndices (Fib) :=
    { toFun := fun i ↦ ⟨centralOrdinaryPairedAxis s hs i, (centralLinearLevi_plane_iff s hs _).mpr i.isLt⟩
      invFun := fun q ↦ ⟨q.val.val, (centralLinearLevi_plane_iff s hs q.val).mp q.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun q ↦ Subtype.ext (Fin.ext rfl) }
  let γ (i : Fin s) := centralOrdinaryPlaneIsotropicCoordinate s hs (centralOrdinaryPairedAxis s hs i) i.isLt
  have hγ : (coords).compact ∘ e = γ := rfl
  have hL : Fintype.card (Sᶜ : Finset Line) = b := by
    have hh : Fintype.card Line = j + b :=
      (Fintype.card_congr (centralOrdinaryLineEquiv s hs hlen)).symm.trans (Fintype.card_fin (j + b))
    rw [Fintype.card_coe, Finset.card_compl, hh, hS]
    omega
  let L : Fin b ≃ (Sᶜ : Finset Line) := Fintype.equivOfCardEq ((Fintype.card_fin b).trans hL.symm)
  have Z₁ := Z₀.reindex e
  rw [hγ, ← compl_compl S] at Z₁
  refine ⟨centralOrdinaryLowestMultiplicityOne hs hpos η hη hlen hform J hJ Z Sᶜ L Z₁ δ hδ, ?_⟩
  intro D ⟨q, hqD, hqS⟩
  have hj : 0 < j := hS ▸ Finset.card_pos.mpr ⟨q, hqS⟩
  obtain ⟨F, x, hx⟩ := centralSign_ordinaryTensorDetection hs hpos η hη hlen hform J hJ Z
    Sᶜ L Z₁ δ τ hj hδ hτ d hd D q hqD (fun h ↦ (Finset.mem_compl.mp h) hqS)
  exact ⟨F, Z₁.basis.coord (fun _ ↦ (true, 0)), x, hx⟩

/-- The positive-plane inducing datum of Lemma 4.4 supplies the same
prescribed quotient, its multiplicity-one lowest compact type throughout
ordinary induction, and detection for every moving set meeting the
prescribed sign lines. -/
theorem centralSign_deformationDetection_of_planeInducingDatum

    (Y : HC.{0} (splitSymplecticPresentation r).pair) (hdatum : CentralPlaneInducingDatum hs hpos η hη hlen hform Y)
    (δ τ : CompactType A₀)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (hτ : (originalNativeCompactWeightData r).IsHighestWeight τ
      (originalNativeCompactWeight r (fun i ↦ (signDetectingWeight s j b i : ℂ))))
    (d : RationalRepresentation A₀ M)
    (hd : ∀ (p : K₀) B, atPoint p.ofConv d B =
      dualSymmetricCongruence ((originalNativeSymplecticMatrixCoordinates r).points p) B) :
    let U := Fin δ.dim → ℂ
    let ρ := (pointRepresentation (B := A) d).tprod (pointRepresentation (B := A) δ.action)
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry (G) O T)
      (Z : Representations.{0} J.leviPair) (S : Finset Line) (ν : Module.Dual ℂ (G).splitSpace),
      (I₀).SameCompactRestrictions J ∧ S.card = j ∧ J.IsDominant ν ∧
      (∀ (H : (G).splitSpace) (H₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        H.val.val = (1 : ℂ) ⊗ₜ[ℝ] H₀ → (ν H).im = 0) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane (Fib) (P) (coords))
        (coords).compact (centralOrdinarySubsetSign s hs S)) ∧
      OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν) ∧
      J.HasOuterCompactMultiplicityOne Z δ.action ∧
      ∀ (D : Finset Line), (∃ q ∈ D, q ∈ S) →
        ∃ (F : U →ₗ[ℂ] Z.V) (ℓ : Module.Dual ℂ Z.V)
          (x : isotypic (K := K₀) (pointRepresentation (B := A) τ.action) ρ),
          J.DetectsByMatchedTensorAction Z δ.action F
            (centralMovingLineDirection hs hpos η hη hlen hform D) (lower) ℓ x.val := by
  classical
  intro U ρ
  obtain ⟨J, hJ, Z, S, ν, hS, hν, hreal, ⟨Z₀⟩, hquot⟩ := hdatum
  obtain ⟨hm, hdet⟩ := centralSign_deformationDetection_of_prescribed_fibre
    hs hpos η hη hlen hform J hJ Z S hS Z₀ δ τ hδ hτ d hd
  exact ⟨J, Z, S, ν, hJ, hS, hν, hreal, ⟨Z₀⟩, hquot, hm, hdet⟩

end ClassicalFPP.SectionFour
