import ClassicalFPP.SectionFourNativeFactorCartanOrder
import ClassicalFPP.SectionFourOriginalNativeOrderedRho
import ClassicalFPP.SectionFourOriginalInvariantForm

/-! The actual native matrix parameter row in the original full-weight basis. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance realKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance complexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

private theorem fullWeight_single_evaluation {n : ℕ}
    (ψ : Module.Dual ℂ (originalNativeFullCartan n)) (H : originalNativeFullCartan n)
    (i : Fin n) (z : ℂ) (hH : originalNativeFullCartanCoordinates n H = Pi.single i z) :
    ψ H = z * (originalNativeFullWeightBasis n).repr ψ i := by
  have he := congrArg (fun η : Module.Dual ℂ (originalNativeFullCartan n) ↦ η H)
    ((originalNativeFullWeightBasis n).sum_repr ψ)
  have he' : (∑ j, (originalNativeFullWeightBasis n).repr ψ j *
      originalNativeFullCartanCoordinates n H j) = ψ H := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      originalNativeFullWeightBasis_eval] using he
  rw [hH] at he'
  simpa [Pi.single_apply, mul_comm] using he'.symm

variable {n : ℕ} (c : Fin n → ℝ) (a : ℝ) (ha : 0 < a) (μ : Fin n → ℤ) (hμ : Antitone μ)
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "t" => c ∘ (axes).symm ∘ Sum.inl
local notation "σ" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "ε" => compactFactorSigns p q
local notation "e₁" => contentLocalNativeOrderedFactorLieEquiv c a ha μ hμ
local notation "r₁" => contentLocalNativeOrderedFactorCartanEquiv c a ha μ hμ
local notation "E" => contentLocalNativeOrderedProductLieEquiv c a ha μ hμ
local notation "r" => contentLocalNativeOrderedCartan c a ha μ hμ

private theorem localCartan_inverse_coordinates (H : matrixDiagonalLie m) (j : Fin m) :
    originalNativeFullCartanCoordinates m ((r₁).symm H) j =
      ((ε j : ℝ) : ℂ) * H.val ((σ).symm j) ((σ).symm j) := by
  have he := congrArg (fun K : matrixDiagonalLie m ↦ K.val ((σ).symm j) ((σ).symm j))
    ((r₁).apply_symm_apply H)
  change originalNativePositiveLieEquiv p q a ha
    ((LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m (compactFactorSignedLevel p q a)))
      ((r₁).symm H)) ((σ) ((σ).symm j)) ((σ) ((σ).symm j)) = _ at he
  rw [Equiv.apply_symm_apply, originalNativePositiveLieEquiv_fullCartan,
    Matrix.diagonal_apply_eq] at he
  have hs : ((ε j : ℝ) : ℂ) * ((ε j : ℝ) : ℂ) = 1 := by
    exact_mod_cast compactFactorSigns_square p q j
  calc
    _ = ((ε j : ℝ) : ℂ) * (((ε j : ℝ) : ℂ) *
        originalNativeFullCartanCoordinates m ((r₁).symm H) j) := by
      rw [← mul_assoc, hs, one_mul]
    _ = _ := congrArg (fun z : ℂ ↦ ((ε j : ℝ) : ℂ) * z) he

private theorem localCartan_inverse_unit (i : Fin m) :
    originalNativeFullCartanCoordinates m ((r₁).symm (matrixDiagonalUnit m i)) =
      Pi.single ((σ) i) (((ε ((σ) i) : ℝ) : ℂ)) := by
  funext j
  rw [localCartan_inverse_coordinates]
  by_cases hj : j = (σ) i
  · subst j
    simp [matrixDiagonalUnit_coe]
  · have hi : (σ).symm j ≠ i := by
      intro he
      exact hj (((σ).apply_symm_apply j).symm.trans (congrArg (σ) he))
    simp [matrixDiagonalUnit_coe, Matrix.single_apply, Pi.single_apply, hi, hi.symm, hj]

variable (hc : c ≠ 0)
  (hadapt : ∀ α : (originalNativeFullCartan n).root,
    (originalLowestPositiveCartan n μ hμ).rootBase.IsPos α →
      0 ≤ (α.1 (originalNativeFullCartanParameter n c)).re)
local notation "Q" => originalAdaptedGradingParabolic n μ hμ c hc hadapt
local notation "I" => productMatrixCartanInclusion (Q) m (E) (r) rfl

private theorem orderedCartanSection_first (H : matrixDiagonalLie m) :
    (I) H = originalProductFirstCartanInclusion (axes) ((r₁).symm H) := by
  let K := (r₁).symm H
  let j := LieSubalgebra.inclusion (Q).cartan_le_levi
  let j₁ := LieSubalgebra.inclusion (originalFullCartan_le_gradedLevi m (t))
  have hloc : (e₁).symm H.val = j₁ K := by
    apply (e₁).injective
    have he := DFunLike.congr_fun
      (contentLocalNativeOrderedFactorCartan_square c a ha μ hμ) K
    change ((r₁) ((r₁).symm H)).val = (e₁) (j₁ K) at he
    rw [LieEquiv.apply_symm_apply] at he
    exact ((e₁).apply_symm_apply H.val).trans he
  have hprod : (E) (H.val, 0) =
      contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha)
        ((e₁).symm H.val, 0) := rfl
  have hi : j ((I) H) = (E) (H.val, 0) :=
    DFunLike.congr_fun (productMatrixCartanInclusion_square (Q) m (E) (r) rfl) H
  have hj : j (originalProductFirstCartanInclusion (axes) K) =
      contentLeviProductLieEquiv c (axes) (contentLocalProductAxes_abs_disjoint c a ha) (j₁ K, 0) :=
    DFunLike.congr_fun (originalProductFirstCartanInclusion_square c (axes)
      (contentLocalProductAxes_abs_disjoint c a ha)) K
  apply Subtype.ext
  have heq : j ((I) H) = j (originalProductFirstCartanInclusion (axes) K) := hi.trans (hprod.trans
    ((congrArg (fun x ↦ contentLeviProductLieEquiv c (axes)
      (contentLocalProductAxes_abs_disjoint c a ha) (x, 0)) hloc).trans hj.symm))
  exact congrArg (fun x : (Q).l ↦ x.val) heq

private theorem firstCartan_coordinates (K : originalNativeFullCartan m) (j : Fin n) :
    originalNativeFullCartanCoordinates n (originalProductFirstCartanInclusion (axes) K) j =
      Sum.elim (originalNativeFullCartanCoordinates m K) (fun _ ↦ 0) ((axes) j) := by
  change (originalNativeFullCartanCoordinates n)
    ((originalNativeFullCartanCoordinates n).symm _) j = _
  rw [LinearEquiv.apply_symm_apply]
  change Sum.elim (originalNativeFullCartanCoordinates m K)
    (originalNativeFullCartanCoordinates (contentLocalComplementSet c a).card 0) ((axes) j) = _
  rw [map_zero]
  cases (axes) j <;> rfl

/-- A diagonal unit in the actual height order has exactly one original
Cartan coordinate. Its sign records the negative-axis contragredient. -/
theorem originalNativeOrderedCartanSection_coordinates (i : Fin m) :
    originalNativeFullCartanCoordinates n ((I) (matrixDiagonalUnit m i)) =
      Pi.single ((axes).symm (.inl ((σ) i))) (((ε ((σ) i) : ℝ) : ℂ)) := by
  funext j
  rw [orderedCartanSection_first, firstCartan_coordinates, localCartan_inverse_unit]
  obtain ⟨j, rfl⟩ := (axes).symm.surjective j
  cases j with
  | inl j =>
    simp only [Equiv.apply_symm_apply, Sum.elim_inl, Pi.single_apply]
    simp only [(axes).symm.injective.eq_iff, Sum.inl.injEq]
  | inr j =>
    simp only [Equiv.apply_symm_apply, Sum.elim_inr, Pi.single_apply]
    simp only [(axes).symm.injective.eq_iff, reduceCtorEq, if_false]

/-- The exact actual native matrix row equals the signed original
weight coefficient at the actual chosen original axis and height permutation. -/
theorem originalNativeOrdered_parameter_row_coordinates
    (ψ : Module.Dual ℂ (Q).C.h) (i : Fin m) :
    productMatrixParameterRow (Q) m (E) (r) rfl ψ i =
      (((ε ((σ) i) : ℝ) : ℂ)) * (originalNativeFullWeightBasis n).repr ψ
        ((axes).symm (.inl ((σ) i))) := by
  change ψ ((I) (matrixDiagonalUnit m i)) = _
  exact fullWeight_single_evaluation ψ ((I) (matrixDiagonalUnit m i))
    ((axes).symm (.inl ((σ) i))) (((ε ((σ) i) : ℝ) : ℂ))
    (originalNativeOrderedCartanSection_coordinates c a ha μ hμ hc hadapt i)

end ClassicalFPP.SectionFour
