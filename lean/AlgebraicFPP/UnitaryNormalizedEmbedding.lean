import AlgebraicFPP.UnitaryExteriorGrade
import AlgebraicFPP.UnitaryRestrictedGrade
import AlgebraicFPP.UnitaryInflatedHeight
import AlgebraicFPP.InductionStageHighest

/-! The compact multiplicity at the extremal grade. -/
noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix TauCeti.Comodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace UnitaryMatrixCoordinates.BlockInductionCoordinates
open SectionFour RationalComodule Representations UnitarySection
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

local notation "I" => Fin (p+q)
local notation "M" => UnitaryMatrixLie p q
variable [FiniteDimensional ℂ g]

/-- The multiplicity of the lowest compact type in any degree
embeds into a compact weight space of the normalized coefficient.
It vanishes in all degrees other than the prescribed one. -/
theorem normalized_embedding (hc : C.HasStandardCompactTypes) (hd : d.IsValid)
    (Z : Representations.{0} Q.leviPair) (U : Representations.{0} Q.parabolicPair)
    (hZ : Q.HasHeightScalar Z) (hU : Q.IsNormalizedInflation Z U) (n : ℕ) :
    let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
    let Y := Q.stage.induced n U
    letI := τ.action
    letI := Y.coaction
    ∃ f : Hom ℂ (ℂ ⊗[ℝ] A) (Fin τ.dim → ℂ) Y.V →ₗ[ℂ] U.V,
      Function.Injective f ∧ (n ≠ d.inductionDegree → ∀ q, f q = 0) ∧
      (∀ T, ∃ z : ℂ, ∀ q, U.action (Q.parabolicPair.inclusion T) (f q) = z • f q) ∧
      ∀ T (b : (I) → ℂ), C.lie (Q.ambientPair.inclusion T) = diagonal b →
        ∀ q, U.action (Q.parabolicPair.inclusion T) (f q) =
          (d.angularTrace 0 (diagonal b) + d.radicalSum b) • f q := by
  let τ := F.compactType d.lowestWeight hd.2.2.2.2.2.2
  letI := τ.action
  letI := (Q.stage.induced n U).coaction
  letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
  obtain ⟨a,ha,hs⟩ := Q.inflated_height Z U hZ hU
  obtain ⟨u,hu,h₀,he⟩ := Q.exterior_grade n a.tangent ha
  obtain ⟨v,hv,hv'⟩ := Q.restricted_grade hc hd a.tangent ha
  obtain ⟨f,hf,hg,hT,hw⟩ := a.highest_embedding U _ hs n τ.action
    (Q.height_tangent_central a.tangent ha) hu hv
    (d.lowest_diagonal_identity hd (fun i ↦ (blockHeight d i : ℂ)))
  refine ⟨f,hf,fun h ↦ hg (h₀ h),hT,?_⟩
  intro T b ht
  rw [← d.lowest_diagonal_identity hd b]
  exact hw T _ _ (he T b ht) (hv' T b ht)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
