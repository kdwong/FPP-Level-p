import SharedGK.Modules.Basic
import AlgebraicFPP.CompactColumnInvolution
import AlgebraicFPP.SpecialUnitaryColumns
import AlgebraicFPP.UnitaryDeterminantKernel
import AlgebraicFPP.UnitaryColumnBlocks
import ClassicalFPP.SectionSixCompactUnitaryPointImage
import SharedGK.HermitianForms.Hermitian

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups WithConv
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 730000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.CompactFactor
open RationalComodule

open Matrix TauCeti.GeneralLinear
open ABPTV SectionFour SectionSix
variable (p q : ℕ)
local notation "L" => CompactUnitaryFactorAlgebra p q
local notation "B" => ℂ ⊗[ℝ] (L)
local notation "I" => Fin (p+q)
local notation "U" => (compactUnitaryFactorUniversal p q).val
local notation "P₀" => compactUnitaryMatrixPair p q
local notation "V" => (Fin (p+q) → ℂ)
local notation "C₀" => compactUnitaryFactorCoordinates p q
attribute [local instance 100] LieRing.ofAssociativeRing
open SectionNine
local notation "s₀" => restriction (specialCompact p q)
local notation "A₀" => realCoordinate (specialCompact p q)
local notation "B₀" => ℂ ⊗[ℝ] (A₀)

open ABPTV.ScalarCircle
variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] realCoordinate (specialCompact p q)) g}
    (R : P.Presentation)
local notation "ρ" => restrictedColumns p q R (s₀)

/-- The image of the complex compact group on the defining space is
the determinant-one subgroup of the block diagonal group. -/
theorem specialCompact_image [NeZero (p+q)] (X : Module.End ℂ (V)) :
    (∃ k, (ρ) k = X) ↔ (∃ b : UnitaryCompactMatrixGroup p q,
      unitaryBlockDiagonal b.1.val b.2.val = arrayOf X) ∧ LinearMap.det X = 1 := by
  have hd (Y : Module.End ℂ (V)) : (arrayOf Y).det = LinearMap.det Y :=
    LinearMap.det_toMatrix' Y
  constructor
  · rintro ⟨k,rfl⟩
    let v := (R.point k).comp (s₀).toAlgHom
    rw [← hd,restrictedColumns_array]
    exact ⟨⟨(C₀).points (toConv v),(unitary_columns_point p q v).symm⟩,
      (specialCompact_points p q v).mp ⟨R.point k,rfl⟩⟩
  · rintro ⟨⟨b,hb⟩,hx⟩
    let v := ((C₀).points.symm b).ofConv
    have hv : (U).map v = arrayOf X := by
      rw [unitary_columns_point]
      change unitaryBlockDiagonal ((C₀).points ((C₀).points.symm b)).1.val
        ((C₀).points ((C₀).points.symm b)).2.val = _
      rwa [MulEquiv.apply_symm_apply]
    obtain ⟨w,hw⟩ := (specialCompact_points p q v).mpr (by rw [hv,hd,hx])
    obtain ⟨k,hk⟩ := R.point_surjective w
    refine ⟨k,(LinearMap.toMatrixAlgEquiv' :
      Module.End ℂ (V) ≃ₐ[ℂ] UnitaryMatrixLie p q).injective ?_⟩
    change arrayOf ((ρ) k) = arrayOf X
    rw [restrictedColumns_array,hk,hw,hv]

/-- Real compact points preserve the standard positive form. -/
theorem specialCompact_unitary (k : WithConv ((A₀) →ₐ[ℝ] ℝ)) :
    arrayOf ((ρ) (realPointsIn R.pointsEquiv k)) ∈ unitary (Matrix I I ℂ) := by
  let f := k.ofConv.comp (realRestriction (specialCompact p q)).toAlgHom
  have he : R.point (realPointsIn R.pointsEquiv k) = complexPoint (A₀) k.ofConv :=
    congrArg WithConv.ofConv (R.pointsEquiv.apply_symm_apply (complexPointHom (A₀) k))
  have hc : (complexPoint (A₀) k.ofConv).comp (s₀).toAlgHom = complexPoint (L) f := by
    apply AlgHom.ext
    intro a
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | tmul z a =>
      change complexPoint _ _ (z ⊗ₜ[ℝ] realRestriction (specialCompact p q) a) = _
      rw [complexPoint_tmul,complexPoint_tmul]
      rfl
  rw [restrictedColumns_array,he,hc,← compactUnitaryDefiningRepresentation_point]
  exact compactUnitaryPointMatrix_unitary p q f

end ClassicalFPP.CompactFactor
