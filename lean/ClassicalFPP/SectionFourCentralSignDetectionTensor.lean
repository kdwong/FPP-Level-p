import ClassicalFPP.SectionFourSignExteriorTensorPairing
import ClassicalFPP.SectionFourSignDualDetection
import ClassicalFPP.SectionFourSignSymmetricDual

/-! The tensor representing the moving sign functional for two exterior columns. -/

noncomputable section

open Module Representation WithConv ClassicalFPP.RationalComodule
open LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

variable {n a b c d : ℕ}
local notation "A₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K₀" => WithConv (A →ₐ[ℂ] ℂ)
local notation "V₀" => Fin n → ℂ
local notation "E[" i "]" => (⋀[ℂ]^i V₀)
local notation "M₀" => symmetricMatrices (Fin n)
local notation "F₀" => (E[c] ⊗[ℂ] E[d])
local notation "D₀" => TensorProduct.dualDistribEquiv ℂ M₀ F₀
local notation "N" => originalNativeSymplecticMatrixCoordinates n

private local instance exteriorFinite (i : ℕ) : FiniteDimensional ℂ E[i] :=
  Module.Finite.of_basis ((Pi.basisFun ℂ (Fin n)).exteriorPower i)

private local instance exteriorTensorAddCommGroup (i j : ℕ) :
    AddCommGroup (E[i] ⊗[ℂ] E[j]) := TensorProduct.addCommGroup

private local instance sourceAddCommGroup :
    AddCommGroup ((E[1] ⊗[ℂ] E[1]) ⊗[ℂ] (E[a] ⊗[ℂ] E[b])) := TensorProduct.addCommGroup

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (r : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

/-- The contragredient tensor with two exterior columns, using the
trace pairing on symmetric matrices and two complementary volume pairings. -/
def centralSignDetectionTensorMap
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0) :
    Module.Dual ℂ (M₀ ⊗[ℂ] F₀) →ₗ[ℂ] (E[1] ⊗[ℂ] E[1]) ⊗[ℂ] (E[a] ⊗[ℂ] E[b]) :=
  (TensorProduct.map (signLowerDualToDegreeOne n)
    (signExteriorTensorVolumeEquiv h1 h2 ω hω η hη).symm.toLinearMap).comp (D₀).symm.toLinearMap

/-- In any basis fixing the moving axes, the product of the moving
trace functional and a tensor coordinate is represented by the moving
squares times the complementary wedges in that basis. -/
theorem centralSignDetectionTensorMap_moving_value_in_basis {L : Type*}
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0)
    (B : Basis (Fin n) ℂ V₀)
    (S₁ : Set.powersetCard (Fin n) a) (S₂ : Set.powersetCard (Fin n) b)
    (T₁ : Set.powersetCard (Fin n) c) (T₂ : Set.powersetCard (Fin n) d)
    (hS₁ : S₁.val = T₂.valᶜ) (hS₂ : S₂.val = T₁.valᶜ) (axis : L → Fin n) (J : Finset L)
    (hB : ∀ q ∈ J, B (axis q) = Pi.basisFun ℂ (Fin n) (axis q)) :
    let u (i : Fin n) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ B i)
    let χ := ((B.exteriorPower c).tensorProduct (B.exteriorPower d)).coord (T₁, T₂)
    ∃ t : ℂ, t ≠ 0 ∧ centralSignDetectionTensorMap h1 h2 ω hω η hη
        (D₀ (symmetricTraceDualEquiv (signMovingDiagonal axis J) ⊗ₜ[ℂ] χ)) =
      t • ∑ q ∈ J, (u (axis q) ⊗ₜ[ℂ] u (axis q)) ⊗ₜ[ℂ]
        (B.exteriorPower a S₁ ⊗ₜ[ℂ] B.exteriorPower b S₂) := by
  intro u χ
  let E := signExteriorTensorVolumeEquiv h1 h2 ω hω η hη
  let w := B.exteriorPower a S₁ ⊗ₜ[ℂ] B.exteriorPower b S₂
  obtain ⟨t, ht, he⟩ := signExteriorTensorVolumePair_complCoord h1 h2 ω hω η hη B
    S₁ S₂ T₁ T₂ hS₁ hS₂
  have hw : E.symm χ = t⁻¹ • w := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, signExteriorTensorVolumeEquiv_apply,
      he, smul_smul, inv_mul_cancel₀ ht, one_smul]
  refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
  change TensorProduct.map (signLowerDualToDegreeOne n) E.symm.toLinearMap
    ((D₀).symm (D₀ (symmetricTraceDualEquiv (signMovingDiagonal axis J) ⊗ₜ[ℂ] χ))) = _
  rw [LinearEquiv.symm_apply_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe, hw,
    signLowerDualToDegreeOne_movingSquares, TensorProduct.tmul_smul, TensorProduct.sum_tmul]
  apply congrArg (t⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro q hq
  dsimp only [u, w]
  rw [hB q hq]

/-- The moving trace functional in the original coordinate basis. -/
theorem centralSignDetectionTensorMap_moving_value {L : Type*}
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0)
    (S₁ : Set.powersetCard (Fin n) a) (S₂ : Set.powersetCard (Fin n) b)
    (T₁ : Set.powersetCard (Fin n) c) (T₂ : Set.powersetCard (Fin n) d)
    (hS₁ : S₁.val = T₂.valᶜ) (hS₂ : S₂.val = T₁.valᶜ) (axis : L → Fin n) (J : Finset L) :
    let B := Pi.basisFun ℂ (Fin n)
    let u (i : Fin n) := exteriorPower.ιMulti ℂ 1 (fun _ ↦ B i)
    let χ := ((B.exteriorPower c).tensorProduct (B.exteriorPower d)).coord (T₁, T₂)
    ∃ t : ℂ, t ≠ 0 ∧ centralSignDetectionTensorMap h1 h2 ω hω η hη
        (D₀ (symmetricTraceDualEquiv (signMovingDiagonal axis J) ⊗ₜ[ℂ] χ)) =
      t • ∑ q ∈ J, (u (axis q) ⊗ₜ[ℂ] u (axis q)) ⊗ₜ[ℂ]
        (B.exteriorPower a S₁ ⊗ₜ[ℂ] B.exteriorPower b S₂) :=
  centralSignDetectionTensorMap_moving_value_in_basis h1 h2 ω hω η hη (Pi.basisFun ℂ (Fin n))
    S₁ S₂ T₁ T₂ hS₁ hS₂ axis J (fun _ _ ↦ rfl)

/-- The two complementary volume pairings intertwine the original
compact action on the dual of the noncompact tensor product. -/
theorem centralSignDetectionTensorMap_intertwines
    (h1 : Module.finrank ℂ V₀ = a + d) (h2 : Module.finrank ℂ V₀ = b + c)
    (ω : Module.Dual ℂ E[a + d]) (hω : ω ≠ 0)
    (η : Module.Dual ℂ E[b + c]) (hη : η ≠ 0)
    (r : RationalRepresentation A₀ M₀)
    (hr : ∀ (p : K₀) B, atPoint p.ofConv r B = dualSymmetricCongruence ((N).points p) B)
    (p : K₀) (z : Module.Dual ℂ (M₀ ⊗[ℂ] F₀)) :
    let μ := pointRepresentation (centralNativeExteriorTensorDetInverse n c d)
    let ρ := (pointRepresentation r).tprod μ
    centralSignDetectionTensorMap h1 h2 ω hω η hη (ρ.dual p z) =
      atPoint p.ofConv (centralNativeSignPieriSource n a b)
        (centralSignDetectionTensorMap h1 h2 ω hω η hη z) := by
  intro μ ρ
  let E := signExteriorTensorVolumeEquiv h1 h2 ω hω η hη
  let L := TensorProduct.map (signLowerDualToDegreeOne n) E.symm.toLinearMap
  have hE (f : Module.Dual ℂ F₀) : E.symm (μ.dual p f) =
      atPoint p.ofConv (centralNativeExteriorTensorDetInverse n a b) (E.symm f) := by
    apply E.injective
    apply LinearMap.ext
    intro v
    change E (E.symm (μ.dual p f)) v = E (atPoint p.ofConv
      (centralNativeExteriorTensorDetInverse n a b) (E.symm f)) v
    rw [LinearEquiv.apply_symm_apply, signExteriorTensorVolumeEquiv_apply h1 h2 ω hω η hη,
      signExteriorTensorVolumePair_atPoint h1 h2, ← signExteriorTensorVolumeEquiv_apply h1 h2 ω hω η hη,
      LinearEquiv.apply_symm_apply]
    rfl
  have hD : (D₀).symm (ρ.dual p z) = ((pointRepresentation r).dual.tprod μ.dual) p ((D₀).symm z) := by
    apply (D₀).injective
    rw [LinearEquiv.apply_symm_apply, dualDistribEquiv_tprod_intertwines, LinearEquiv.apply_symm_apply]
  change L ((D₀).symm (ρ.dual p z)) =
    atPoint p.ofConv (centralNativeSignPieriSource n a b) (L ((D₀).symm z))
  rw [hD]
  generalize (D₀).symm z = t
  clear hD
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]
  | tmul f g =>
    change L ((pointRepresentation r).dual p f ⊗ₜ[ℂ] μ.dual p g) =
      atPoint p.ofConv (centralNativeSignPieriSource n a b) (L (f ⊗ₜ[ℂ] g))
    simp only [L, TensorProduct.map_tmul, LinearEquiv.coe_coe]
    rw [signLowerDualToDegreeOne_intertwines n r hr, hE, centralNativeSignPieriSource_atPoint]

end ClassicalFPP.SectionFour
