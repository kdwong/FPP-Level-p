import ClassicalFPP.SectionFourTrivialActualCompactReference
import ClassicalFPP.SectionFourTrivialAlgebraicRealDetection

noncomputable section

set_option quotPrecheck false

open LieAlgebra WithConv Representation Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {r : ℕ}

local notation "rank" => r + 1
local notation "P" => originalSymplecticCartanPair rank
local notation "C" => compactSymplecticCoordinateAlgebra rank
local notation "A" => ℂ ⊗[ℝ] C
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin rank) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "s" => complexPointHom C
local notation "κ" c => ((pointRepresentation c).comp s)
local notation "Vec" δ => (Fin (δ).dim → ℂ)

/-- The derivative of the moving action has a nonzero matrix coefficient
between the indicated compact isotypic subspaces in a real Lie direction. -/
private def hasRealDetection (Y : Representations (P).pairCoordinates)
    (δ γ : CompactType C) (Δ : g →ₗ[ℂ] Module.End ℂ Y.V)
    (B : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ) : Prop :=
  ∃ (X : g₀) (x : isotypic (κ δ.action) (κ Y.coaction))
    (y : isotypic (κ γ.action) (κ Y.coaction)),
    B y.val (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) x.val) ≠ 0

def PrescribedDetectedAffineFamily
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y₀ : Representations (P).pairCoordinates) (Y : ℂ → Representations (P).pairCoordinates)
    (ev₀ : Y₀.V →ₗ[ℂ] W) (ev : ∀ v, (Y v).V →ₗ[ℂ] W)
    (δ γ : CompactType C) : Prop :=
  ∃ (F : ∀ v : ℂ, Y₀.V ≃ₗ[ℂ] (Y v).V)
    (Δ : g →ₗ[ℂ] Module.End ℂ Y₀.V) (H₀ : Y₀.V →ₗ⋆[ℂ] Y₀.V →ₗ[ℂ] ℂ),
    (∀ v, (Y v).coact.comp (F v).toLinearMap =
      ((F v).toLinearMap.rTensor A).comp Y₀.coact) ∧
    (∀ v x, ev v (F v x) = ev₀ x) ∧
    (∀ v X x, (Y v).action X (F v x) = F v (Y₀.action X x + v • Δ X x)) ∧
    H₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < (H₀ x x).re) ∧
    (∀ (k : K) (x y : Y₀.V),
      H₀ (atPoint (s k).ofConv Y₀.coaction x) (atPoint (s k).ofConv Y₀.coaction y) = H₀ x y) ∧
    (∀ X : g₀, ∀ x y, H₀ (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) x) y =
      H₀ x (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) y)) ∧
    hasRealDetection (r := r) Y₀ δ γ Δ H₀

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 2600 in
theorem prescribedDetectedAffineFamily_of_reference
    {W : Type} [AddCommGroup W] [Module ℂ W]
    (Y₀ : Representations (P).pairCoordinates) (Y : ℂ → Representations (P).pairCoordinates)
    (ev₀ : Y₀.V →ₗ[ℂ] W) (ev : ∀ v, (Y v).V →ₗ[ℂ] W)
    (δ γ : CompactType C)
    (href : HasOriginalCompactReference (n := rank) Y₀ Y ev₀ ev)
    (i₀ : letI := δ.action; letI := Y₀.coaction; Hom ℂ A (Vec δ) Y₀.V)
    (i₁ : letI := δ.action; letI := (Y 1).coaction; Hom ℂ A (Vec δ) (Y 1).V)
    (hi : ∀ x, ev₀ (i₀ x) = ev 1 (i₁ x))
    (hInjective : letI := δ.action; letI := (Y 1).coaction
      ∀ j₀ j₁ : Hom ℂ A (Vec δ) (Y 1).V, (∀ v, ev 1 (j₀ v) = ev 1 (j₁ v)) → j₀ = j₁)
    (f : letI := γ.action; letI := compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)
      Hom ℂ A (Vec γ) ((Vec δ) ⊗[ℂ] symmetricMatrices (Fin rank)))
    (u : Vec γ)
    (hnonzero : letI := δ.action; letI := γ.action
      letI := Y₀.coaction; letI := (Y 1).coaction
      letI := compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)
      (upperTensorActionEvaluation (Y 1) i₁.toLinearMap (ev 1) -
        upperTensorActionEvaluation Y₀ i₀.toLinearMap ev₀) (f u) ≠ 0) :
    γ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)) ∧
      PrescribedDetectedAffineFamily (r := r) Y₀ Y ev₀ ev δ γ := by
  obtain ⟨F, Δ, H₀, hco, hEval, hAction, hcov, hs, hpos, hInv, hSym⟩ := href
  let _ := δ.action
  let _ := Y₀.coaction
  let _ := (Y 1).coaction
  let _ := γ.action
  let _ := compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)
  have hocc : γ.Occurs (compactPieriTensorCoaction δ (lemma47SymmetricSquare rank)) := by
    refine ⟨f, fun hf ↦ hnonzero ?_⟩
    change (upperTensorActionEvaluation (Y 1) i₁.toLinearMap (ev 1) -
      upperTensorActionEvaluation Y₀ i₀.toLinearMap ev₀) (f.toLinearMap u) = 0
    rw [hf, LinearMap.zero_apply, map_zero]
  let F₁ : Hom ℂ A Y₀.V (Y 1).V := ⟨(F 1).toLinearMap, (hco 1).symm⟩
  let j := F₁.comp i₀
  have hj : i₁ = j := hInjective i₁ j (fun x ↦ (hi x).symm.trans (hEval 1 (i₀ x)).symm)
  have hj' (x : Vec δ) : i₁ x = F 1 (i₀ x) :=
    DFunLike.congr_fun hj x
  let _ : IsSemisimpleRepresentation (κ Y₀.coaction) :=
    originalCompactRealPointRepresentation_semisimple rank Y₀.coaction
  obtain ⟨B, hB, hpB, hiB⟩ := exists_originalCompactInvariantPositiveForm γ.action
  have h : hasRealDetection (r := r) Y₀ δ γ Δ H₀ :=
    plateauTrivialLine_real_detection_of_affine_action
      Y₀ (Y 1) (F 1) Δ (fun X x ↦ by simpa only [one_smul] using hAction 1 X x)
      hcov δ γ i₀ i₁ hj' ev₀ (ev 1)
      (hEval 1) f u hnonzero H₀ hs hpos hInv B hB hpB hiB
  exact ⟨hocc, F, Δ, H₀, hco, hEval, hAction, hs, hpos, hInv, hSym, h⟩

end ClassicalFPP.SectionFour
