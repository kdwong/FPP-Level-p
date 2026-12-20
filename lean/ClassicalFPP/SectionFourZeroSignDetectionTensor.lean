import ClassicalFPP.SectionFourSignSymmetricDual
import ClassicalFPP.SectionFourSignExteriorDuality
import ClassicalFPP.SectionFourSignDualDetection

/-! The tensor representing the evaluated moving action in the minimal
principal series. -/

noncomputable section

open Module Representation WithConv ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a k : ℕ}
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => WithConv (A →ₐ[ℂ] ℂ)
local notation "V₀" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "B₀" => Pi.basisFun ℂ (Fin n)
local notation "M₀" => symmetricMatrices (Fin n)
local notation "N" => originalNativeSymplecticMatrixCoordinates n

attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlgebra Langlands.RealCoveringGroups

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((B₀).exteriorPower i)

local notation "D" => TensorProduct.dualDistribEquiv ℂ M₀ E[k]
local notation "Src" => ((E[1] ⊗[ℂ] E[1]) ⊗[ℂ] (E[a] ⊗[ℂ] E[0]))

private local instance sourceAddCommGroup : AddCommGroup Src := by
  let _ : AddCommGroup (E[1] ⊗[ℂ] E[1]) := TensorProduct.addCommGroup
  let _ : AddCommGroup (E[a] ⊗[ℂ] E[0]) := TensorProduct.addCommGroup
  exact TensorProduct.addCommGroup

/-- The contragredient of the noncompact tensor with the lowest type,
in the two degree-one factors and the complementary exterior columns. -/
def zeroSignDetectionTensorMap (hm : Module.finrank ℂ V₀ = a + k)
    (ω : Module.Dual ℂ E[a + k]) (hω : ω ≠ 0) :
    Module.Dual ℂ (M₀ ⊗[ℂ] E[k]) →ₗ[ℂ] Src :=
  (TensorProduct.map (signLowerDualToDegreeOne n)
    (signExteriorZeroVolumeEquiv hm ω hω).symm.toLinearMap).comp (D).symm.toLinearMap

/-- In the dual tensor, the product of the moving trace functional and
the sign coordinate is represented by the moving squares tensored with
the complementary wedge. -/
theorem zeroSignDetectionTensorMap_moving_value {L : Type*}
    (hm : Module.finrank ℂ V₀ = a + k) (ω : Module.Dual ℂ E[a + k]) (hω : ω ≠ 0)
    (S : Set.powersetCard (Fin n) k) (T : Set.powersetCard (Fin n) a) (hT : T.val = S.valᶜ)
    (axis : L → Fin n) (J : Finset L) :
    let u (i : Fin n) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ B₀ i)
    let x := (B₀).exteriorPower a T
    let y := (exteriorPower.zeroEquiv ℂ V₀).symm 1
    ∃ c : ℂ, c ≠ 0 ∧ zeroSignDetectionTensorMap hm ω hω
        (D (symmetricTraceDualEquiv (signMovingDiagonal axis J) ⊗ₜ[ℂ] ((B₀).exteriorPower k).coord S)) =
      c • ∑ q ∈ J, (u (axis q) ⊗ₜ[ℂ] u (axis q)) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y) := by
  intro u x y
  obtain ⟨c, hc, he⟩ := signExteriorZeroVolumeEquiv_symm_coord hm B₀ S T hT ω hω
  refine ⟨c, hc, ?_⟩
  change TensorProduct.map (signLowerDualToDegreeOne n)
    (signExteriorZeroVolumeEquiv hm ω hω).symm.toLinearMap
      ((D).symm (D (symmetricTraceDualEquiv (signMovingDiagonal axis J) ⊗ₜ[ℂ]
        ((B₀).exteriorPower k).coord S))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, he,
    signLowerDualToDegreeOne_movingSquares, TensorProduct.tmul_smul, TensorProduct.sum_tmul]

/-- The tensor realization intertwines the original compact action on
the dual of the noncompact tensor product. -/
theorem zeroSignDetectionTensorMap_intertwines
    (hm : Module.finrank ℂ V₀ = a + k) (ω : Module.Dual ℂ E[a + k]) (hω : ω ≠ 0)
    (d : RationalRepresentation A₀ M₀)
    (hd : ∀ (p : K) B, atPoint p.ofConv d B = dualSymmetricCongruence ((N).points p) B)
    (p : K) (z : Module.Dual ℂ (M₀ ⊗[ℂ] E[k])) :
    let μ := pointRepresentation (centralNativeCompactExterior n k)
    let ρ := (pointRepresentation d).tprod μ
    zeroSignDetectionTensorMap hm ω hω (ρ.dual p z) =
      atPoint p.ofConv (centralNativeSignPieriSource n a 0) (zeroSignDetectionTensorMap hm ω hω z) := by
  intro μ ρ
  let E := signExteriorZeroVolumeEquiv hm ω hω
  let L := TensorProduct.map (signLowerDualToDegreeOne n) E.symm.toLinearMap
  have hE (f : Module.Dual ℂ E[k]) : E.symm (μ.dual p f) =
      atPoint p.ofConv (centralNativeExteriorTensorDetInverse n a 0) (E.symm f) := by
    apply E.injective
    apply LinearMap.ext
    intro v
    change E (E.symm (μ.dual p f)) v = E (atPoint p.ofConv
      (centralNativeExteriorTensorDetInverse n a 0) (E.symm f)) v
    rw [LinearEquiv.apply_symm_apply, signExteriorZeroVolumeEquiv_apply hm ω hω,
      signExteriorZeroVolumePair_atPoint hm, ← signExteriorZeroVolumeEquiv_apply hm ω hω,
      LinearEquiv.apply_symm_apply]
    rfl
  have hD : (D).symm (ρ.dual p z) = ((pointRepresentation d).dual.tprod μ.dual) p ((D).symm z) := by
    apply (D).injective
    rw [LinearEquiv.apply_symm_apply, dualDistribEquiv_tprod_intertwines, LinearEquiv.apply_symm_apply]
  change L ((D).symm (ρ.dual p z)) = atPoint p.ofConv (centralNativeSignPieriSource n a 0) (L ((D).symm z))
  rw [hD]
  generalize (D).symm z = t
  clear hD
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | tmul f g =>
    change TensorProduct.map (signLowerDualToDegreeOne n) E.symm.toLinearMap
      (TensorProduct.map ((pointRepresentation d).dual p) (μ.dual p) (f ⊗ₜ[ℂ] g)) =
      atPoint p.ofConv (centralNativeSignPieriSource n a 0)
        (TensorProduct.map (signLowerDualToDegreeOne n) E.symm.toLinearMap (f ⊗ₜ[ℂ] g))
    simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe]
    rw [signLowerDualToDegreeOne_intertwines n d hd, hE, centralNativeSignPieriSource_atPoint]

end ClassicalFPP.SectionFour
