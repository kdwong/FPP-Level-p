import SharedGK.Modules.Basic
import AlgebraicFPP.HighestGradeRescaling
import AlgebraicFPP.UnitaryCompactCoefficients
import AlgebraicFPP.UnitaryCrossExtremal

/-! The compact tensor with a prescribed corner coefficient on the dual highest line. -/
noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 3600
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
open RationalComodule UnitarySection UnitaryMatrixCoordinates.BlockInductionCoordinates
namespace UnitaryMatrixCoordinates
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [R : P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q}
local notation "K" => AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)
local notation "I" => Fin (p+q)
open UnitaryPieri BilinearCoefficient
local notation "M" => UnitaryMatrixLie p q
local notation:max "Vᶜ" τ:arg => (Fin (CompactType.dim τ) → ℂ)
variable {τ σ : CompactType A} {r : Bool}
  {b : (Fin (p+q)) → (Fin (p+q)) → (Fin σ.dim → ℂ) →ₗ[ℂ] (Fin τ.dim → ℂ)}

variable (C)

theorem pieri_coefficients (hc : C.HasStandardCompactTypes) (hp : 0 < p) (hq : 0 < q)
    {μ ν : UnitaryWeight p q} (hμ : μ.IsDominantIntegral) (hν : ν.IsDominantIntegral)
    (i j : I) (hi : raisedRow p q r i = true) (hj : raisedRow p q r j = false)
    (hw : RowExtremal (topBracket p q) μ.top ν.top (single i j 1))
    (hw' : RowExtremal (bottomBracket p q) μ.bottom ν.bottom (single i j 1))
    (H : K) (hH : C.compactMatrixMap H = heightMatrix d) :
    let τ := F.compactType μ hμ
    let σ := F.compactType ν hν
    let t := ∑ k, μ.matrixEntry k * (blockHeight d k : ℂ)
    ∀ x, HighestGrade (typeLie τ H) t x →
      ∀ φ, HighestGrade.IsDual (typeLie τ H) t x φ →
      ∃ b, C.CompactCoefficients τ σ b ∧ Supported b (raisedRow p q r) ∧
        (∃ y, φ (b i j y) = 1) ∧ JointlyInjective b := by
  intro τ σ t x hx φ hφ
  obtain ⟨_,y,l,z,_,hz,hl,he⟩ := compact_two_row_tensor C.compact hp hq hμ hν
    (hc.1 _ hμ) (hc.1 _ hν) (topBracket p q) (bottomBracket p q)
    brackets_commute hw hw'
  have ht : ∀ v, l (typeLie τ H v) = t * l v :=
    hl H (fun i ↦ (blockHeight d i : ℂ)) ((C.inclusion H).symm.trans hH)
  obtain ⟨w,hw⟩ := hφ.realizes hx l ht z y hz
  let b := corner (fun u v ↦ (component u v).comp z) (raisedRow p q r)
  have hb : C.CompactCoefficients τ σ b := by
    intro T u v e
    have hrow := C.compact_unit_row T u v e
    have hr : raisedRow p q r u = raisedRow p q r v := by rw [raisedRow,raisedRow,hrow]
    have hs : topBracket p q (topVelocity C.compact T) +
        bottomBracket p q (bottomVelocity C.compact T) =
          LieAlgebra.ad ℂ (M) (single u v 1) := by
      unfold topBracket bottomBracket
      rw [LieHom.comp_apply,LieHom.comp_apply,← map_add,blocks_add]
      exact congrArg (LieAlgebra.ad ℂ (M)) ((C.inclusion T).symm.trans e)
    refine Coefficient.corner ?_ hr
    apply of_tensor
    intro a
    rw [he,hs]
  have hw' : φ (b i j w) = 1 := by
    unfold b corner
    rw [if_pos ⟨hi,hj⟩,LinearMap.comp_apply,component_dual,hw]
    simp
  refine ⟨b,hb,corner_supported _ _,⟨w,hw'⟩,hb.injective ⟨i,j,w,?_⟩⟩
  intro he'
  rw [he',map_zero] at hw'
  exact zero_ne_one hw'

end UnitaryMatrixCoordinates

end ClassicalFPP
