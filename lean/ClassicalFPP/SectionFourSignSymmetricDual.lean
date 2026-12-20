import ClassicalFPP.SectionFourSignMovingDual
import ClassicalFPP.SectionFourSignPieriCompact
import ClassicalFPP.PointRepresentation

/-! The trace-dual lower noncompact action in the degree-one tensor. -/

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable (n : ℕ)
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => WithConv (A →ₐ[ℂ] ℂ)
local notation "N" => originalNativeSymplecticMatrixCoordinates n
local notation "V₁" => ⋀[ℂ]^1 (Fin n → ℂ)

/-- The two constructions of the defining compact action use the same
native matrix at every point of the original compact coordinate algebra. -/
theorem centralNativeCompactDefining_atPoint_native (p : K) :
    atPoint p.ofConv (centralNativeCompactDefining n) = ((N).points p).val.mulVecLin := by
  let g := compactSymplecticDefiningPoints n p
  have h : ((compactUniversalCayleyMatrix n).toBlocks₂₂.map p.ofConv) = ((N).points p).val := by
    change ((scalarSymplecticCayley (compactComplexDefiningMatrix n)).map p.ofConv).toBlocks₂₂ = _
    rw [scalarSymplecticCayley_map, ← compactSymplecticDefiningPoints_matrix]
    have hP : scalarSymplecticCayleyMatrix (Fin n) ℂ = symplecticCayleyMatrix (Fin n) := by
      ext i j
      simp [scalarSymplecticCayleyMatrix]
    have hR : scalarSymplecticCayleyInverse (Fin n) ℂ = symplecticCayleyInverse (Fin n) := by
      ext i j
      simp [scalarSymplecticCayleyInverse]
    change (scalarSymplecticCayley g.val.val).toBlocks₂₂ = _
    rw [scalarSymplecticCayley_apply, hP, hR, symplecticComplexCompactEquiv_conjugation,
      originalNativeSymplecticMatrixCoordinates_points]
    rfl
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent p.ofConv.toLinearMap ((centralNativeCompactDefining n).coact v) = _
  rw [centralNativeCompactDefining_component]
  change ((compactUniversalCayleyMatrix n).toBlocks₂₂.map p.ofConv).toLin' v = _
  rw [h]
  rfl

/-- The trace-dual of the lower symmetric matrices is included in the
degree-one tensor by the matrix outer-product identification. -/
def signLowerDualToDegreeOne : Module.Dual ℂ (symmetricMatrices (Fin n)) →ₗ[ℂ]
    (V₁ ⊗[ℂ] V₁) :=
  signDegreeOneMatrixEquiv.symm.toLinearMap.comp
    ((symmetricMatrices (Fin n)).subtype.comp symmetricTraceDualEquiv.symm.toLinearMap)

theorem signLowerDualToDegreeOne_movingSquares {L : Type*} (axis : L → Fin n) (E : Finset L) :
    let u (i : Fin n) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ Pi.basisFun ℂ (Fin n) i)
    signLowerDualToDegreeOne n (symmetricTraceDualEquiv (signMovingDiagonal axis E)) =
      ∑ q ∈ E, u (axis q) ⊗ₜ[ℂ] u (axis q) := by
  intro u
  apply signDegreeOneMatrixEquiv.injective
  change signDegreeOneMatrixEquiv (signDegreeOneMatrixEquiv.symm
    (symmetricTraceDualEquiv.symm (symmetricTraceDualEquiv (signMovingDiagonal axis E)) :
      symmetricMatrices (Fin n)).val) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  exact (signDegreeOneMatrixEquiv_movingSquares axis E).symm

/-- The inclusion of the trace dual into the degree-one tensor
intertwines the original compact action on the negative noncompact
summand and the two defining compact actions. -/
theorem signLowerDualToDegreeOne_intertwines
    (d : RationalRepresentation A₀ (symmetricMatrices (Fin n)))
    (hd : ∀ (p : K) B, atPoint p.ofConv d B = dualSymmetricCongruence ((N).points p) B)
    (p : K) (f : Module.Dual ℂ (symmetricMatrices (Fin n))) :
    signLowerDualToDegreeOne n ((pointRepresentation d).dual p f) =
      atPoint p.ofConv (centralNativeExteriorTensor n 1 1) (signLowerDualToDegreeOne n f) := by
  obtain ⟨D, rfl⟩ := symmetricTraceDualEquiv.surjective f
  let g := (N).points p
  have hg : (N).points (p⁻¹) = g⁻¹ := (N).points.map_inv p
  have h : (pointRepresentation d).dual p (symmetricTraceDualEquiv D) =
      symmetricTraceDualEquiv (symmetricCongruence g.val D) := by
    apply LinearMap.ext
    intro B
    change Matrix.trace (D.val * (atPoint (p⁻¹).ofConv d B).val) =
      Matrix.trace ((symmetricCongruence g.val D).val * B.val)
    rw [hd, dualSymmetricCongruence, hg, inv_inv, symmetricCongruence_val,
      Matrix.transpose_transpose, symmetricCongruence_val]
    rw [← Matrix.mul_assoc D.val _ g.val, Matrix.trace_mul_comm _ g.val]
    simp only [Matrix.mul_assoc]
  rw [h]
  apply signDegreeOneMatrixEquiv.injective
  rw [centralNativeExteriorTensor_atPoint, centralNativeCompactDefining_atPoint_native,
    signDegreeOneMatrixEquiv_congruence]
  simp only [signLowerDualToDegreeOne, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, Submodule.subtype_apply,
    symmetricCongruence_val]
  rfl

end ClassicalFPP.SectionFour
