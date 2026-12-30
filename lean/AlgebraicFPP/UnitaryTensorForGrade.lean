import AlgebraicFPP.UnitaryExtremalTensor
import AlgebraicFPP.HighestGradeRescaling
import AlgebraicFPP.UnitaryRestrictedGrade

/-! The normalized dual of the highest compact grading line. -/
noncomputable section
open TauCeti.Comodule CategoryTheory LieAlgebra Langlands.RealCoveringGroups WithConv Matrix
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1790000
set_option maxRecDepth 5210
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
open UnitaryPieri RationalCoinduction
local notation "Res" => P.compactRestrictionFunctor

/-- A tensor with a prescribed extremal coefficient realizes the same
coefficient with respect to the normalized dual of the highest line. -/
theorem tensor_for_grade (hc : C.HasStandardCompactTypes) (hp : 0 < p) (hq : 0 < q)
    {μ ν : UnitaryWeight p q} (hμ : μ.IsDominantIntegral) (hν : ν.IsDominantIntegral)
    (X : Representations.{0} P) [FiniteDimensional ℂ X.V] {w : X.V}
    (hw : w ≠ 0 → RowExtremal (C.topAction X) μ.top ν.top w)
    (hw' : w ≠ 0 → RowExtremal (C.bottomAction X) μ.bottom ν.bottom w)
    (H : AlgebraicGroupLieAlgebra ℂ B) (hH : C.lie (Q.ambientPair.inclusion H) = heightMatrix d) :
    let τ := F.compactType μ hμ
    let σ := F.compactType ν hν
    letI := corestrictRationalComodule Q.restriction.toCoalgHom τ.action
    let T := RationalComodule.lieAction (B := B) (Fin τ.dim → ℂ) H
    let t := ∑ i, μ.matrixEntry i * (blockHeight d i : ℂ)
    ∃ b : σ.tangentObject P ⟶ tensorProduct (τ.tangentObject P) ((Res).obj X) R.separates,
      ∀ (v : Fin τ.dim → ℂ), HighestGrade T t v →
        ∀ φ : Module.Dual ℂ (Fin τ.dim → ℂ), HighestGrade.IsDual T t v φ →
          ∃ y, HighestGrade.contract φ (linearMap b y) = w := by
  let τ := F.compactType μ hμ
  letI := τ.action
  let r := Q.compactRestriction
  letI := corestrictRationalComodule r.coordinate.toCoalgHom τ.action
  by_cases hw₀ : w = 0
  · refine ⟨0,fun _ _ _ _ ↦ ⟨0,?_⟩⟩
    rw [map_zero,map_zero,hw₀]
  obtain ⟨b,l,_,y,_,hy,hl⟩ := C.compact_tensor_of_extremal hc hp hq hμ hν X (hw hw₀) (hw' hw₀)
  refine ⟨b,fun v hv φ hφ ↦ ?_⟩
  refine hφ.realizes hv l ?_ (linearMap b) y hy
  rw [r.restricted_action τ.action H]
  exact hl (r.tangent H) (fun i ↦ (blockHeight d i : ℂ))
    ((congrArg C.lie (DFunLike.congr_fun r.inclusion_eq H).symm).trans hH)

end UnitaryMatrixCoordinates.BlockInductionCoordinates

end ClassicalFPP
