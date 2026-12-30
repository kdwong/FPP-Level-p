import ClassicalFPP.SectionFourTrivialOriginalCompactReferenceForms
import ClassicalFPP.CompactAlgebraicCoefficientForm
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple
import ClassicalFPP.SectionFourTrivialAlgebraicAffineAction
import ClassicalFPP.SectionFourTrivialOrdinaryEvaluationSeparation
import ClassicalFPP.SectionFourOriginalCompactRealConjugation

noncomputable section

set_option quotPrecheck false

open WithConv TauCeti.Comodule Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance referenceRealKilling (n : ℕ) :
    LieAlgebra.IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance referenceComplexKilling (n : ℕ) :
    LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n : ℕ}

local notation "C" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] C
local notation "K" => WithConv (C →ₐ[ℝ] ℝ)
local notation "s" => complexPointHom C
local notation "P" => originalSymplecticCartanPair n
local notation "g₀" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "g" => ℂ ⊗[ℝ] g₀

private theorem zeroMovingLineEvaluation_conj (D : Finset (Fin n)) (Y : g) :
    zeroMovingLineEvaluation D (realLieConjugation g₀ Y) =
      conj (zeroMovingLineEvaluation D Y) := by
  change (∑ i ∈ D, (symplecticComplexification
      (complexificationConjugation g₀ Y)).val (.inl i) (.inl i)) =
    conj (∑ i ∈ D, (symplecticComplexification Y).val (.inl i) (.inl i))
  rw [symplecticComplexification_conjugation, map_sum]
  rfl

private theorem compactAdjoint_real (k : K) (Y : g₀) :
    realLieConjugation g₀ (atPoint (s k).ofConv (P).adjoint ((1 : ℂ) ⊗ₜ[ℝ] Y)) =
      atPoint (s k).ofConv (P).adjoint ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
  change realLieConjugation g₀ (atPoint (s k).ofConv (compactOriginalAdjoint n)
      ((1 : ℂ) ⊗ₜ[ℝ] Y)) = _
  rw [compactOriginalAdjoint_conjugation,
    show (CoordinateConjugation.complexification C).point (s k) = s k from
      complexificationConjugation_fixed_realPoint k.ofConv]
  change atPoint (s k).ofConv (compactOriginalAdjoint n)
      (complexificationConjugation g₀ ((1 : ℂ) ⊗ₜ[ℝ] Y)) = _
  rw [complexificationConjugation_tmul, map_one]

private theorem selfAdjoint_of_realEvaluationScalars
    {ι V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (π : ι → Module.End ℂ V) (ε : V →ₗ[ℂ] E) (b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ)
    (Λ : (ι → ℂ) →ₗ[ℂ] ℂ) (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hH : ∀ x y, H x y = Λ (fun k ↦ b (ε (π k x)) (ε (π k y))))
    (D : Module.End ℂ V) (a : ι → ℂ) (ha : ∀ k, conj (a k) = a k)
    (hD : ∀ k x, ε (π k (D x)) = a k • ε (π k x)) :
    ∀ x y, H (D x) y = H x (D y) := by
  intro x y
  rw [hH (D x) y, hH x (D y)]
  apply congrArg Λ
  funext k
  rw [hD k x, hD k y]
  calc
    _ = conj (a k) • b (ε (π k x)) (ε (π k y)) := by
      simp only [map_smulₛₗ, LinearMap.smul_apply, starRingEnd_apply]
    _ = a k • b (ε (π k x)) (ε (π k y)) :=
      congrArg (fun z : ℂ ↦ z • b (ε (π k x)) (ε (π k y))) (ha k)
    _ = _ := (map_smul (b (ε (π k x))) (a k) (ε (π k y))).symm

private theorem exists_originalCompactReferenceForm_of_scalarEvaluation
    {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    (c : TauCeti.Comodule ℂ A V) (ε : V →ₗ[ℂ] E)
    (Δ : g →ₗ[ℂ] Module.End ℂ V) (a : g₀ → K → ℂ)
    (hsep : ∀ v, (∀ k : K, ε (atPoint (s k).ofConv c v) = 0) → v = 0)
    (hscalar : ∀ X k v,
      ε (atPoint (s k).ofConv c (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) v)) =
        a X k • ε (atPoint (s k).ofConv c v))
    (hreal : ∀ X k, conj (a X k) = a X k) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ,
      H.IsSymm ∧ (∀ v, v ≠ 0 → 0 < (H v v).re) ∧
      (∀ (k : K) x y, H (atPoint (s k).ofConv c x) (atPoint (s k).ofConv c y) = H x y) ∧
      ∀ X : g₀, ∀ x y, H (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) x) y =
        H x (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) y) := by
  classical
  let B := Module.Free.chooseBasis ℂ E
  obtain ⟨H, hs, hp, hi, Λ, hH⟩ := exists_originalCompactReferenceForm c ε B hsep
  let b : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ :=
    ((finitelySupportedPairing (innerₛₗ ℂ)).comp B.repr.toLinearMap).compl₂ B.repr.toLinearMap
  refine ⟨H, hs, hp, hi, fun X ↦ ?_⟩
  exact selfAdjoint_of_realEvaluationScalars (fun k : K ↦ atPoint (s k).ofConv c) ε b Λ H hH
    (Δ ((1 : ℂ) ⊗ₜ[ℝ] X)) (a X) (hreal X) (hscalar X)

/-- An affine family with a positive compact form whose real linear term is symmetric. -/
def HasOriginalCompactReference
    {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Representations.{0} (P).pairCoordinates) (Y : ℂ → Representations.{0} (P).pairCoordinates)
    (ε₀ : S.V →ₗ[ℂ] E) (ε : ∀ v, (Y v).V →ₗ[ℂ] E) : Prop :=
  ∃ (F : ∀ v : ℂ, S.V ≃ₗ[ℂ] (Y v).V)
    (Δ : g →ₗ[ℂ] Module.End ℂ S.V) (H : S.V →ₗ⋆[ℂ] S.V →ₗ[ℂ] ℂ),
    (∀ v, (Y v).coact.comp (F v).toLinearMap =
      ((F v).toLinearMap.rTensor A).comp S.coact) ∧
    (∀ v x, ε v (F v x) = ε₀ x) ∧
    (∀ v X x, (Y v).action X (F v x) = F v (S.action X x + v • Δ X x)) ∧
    (∀ k : WithConv (A →ₐ[ℂ] ℂ), ∀ X x,
      atPoint k.ofConv S.coaction (Δ X x) =
        Δ (atPoint k.ofConv (P).adjoint X) (atPoint k.ofConv S.coaction x)) ∧
    H.IsSymm ∧ (∀ x, x ≠ 0 → 0 < (H x x).re) ∧
    (∀ (k : K) x y, H (atPoint (s k).ofConv S.coaction x)
      (atPoint (s k).ofConv S.coaction y) = H x y) ∧
    ∀ X : g₀, ∀ x y, H (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) x) y =
      H x (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) y)

theorem hasOriginalCompactReference_of_affine
    {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Representations.{0} (P).pairCoordinates) (Y : ℂ → Representations.{0} (P).pairCoordinates)
    (ε₀ : S.V →ₗ[ℂ] E) (ε : ∀ v, (Y v).V →ₗ[ℂ] E) (D : Finset (Fin n))
    (hAffine : HasAffineAlgebraicAction S Y ε₀ ε (zeroMovingLineEvaluation D))
    (hsep : ∀ v, (∀ k : K, ε₀ (atPoint (s k).ofConv S.coaction v) = 0) → v = 0) :
    HasOriginalCompactReference (n := n) S Y ε₀ ε := by
  obtain ⟨F, Δ, hco, hF, ha, hcov, hΔ⟩ := hAffine
  let ζ := zeroMovingLineEvaluation D
  let Yc (X : g₀) (k : K) := atPoint (s k).ofConv (P).adjoint ((1 : ℂ) ⊗ₜ[ℝ] X)
  have hscalar (X : g₀) (k : K) (v : S.V) :
      ε₀ (atPoint (s k).ofConv S.coaction (Δ ((1 : ℂ) ⊗ₜ[ℝ] X) v)) =
        ζ (Yc X k) • ε₀ (atPoint (s k).ofConv S.coaction v) :=
    (congrArg ε₀ (hcov (s k) ((1 : ℂ) ⊗ₜ[ℝ] X) v)).trans
      (hΔ (Yc X k) (atPoint (s k).ofConv S.coaction v))
  have hreal (X : g₀) (k : K) : conj (ζ (Yc X k)) = ζ (Yc X k) :=
    (zeroMovingLineEvaluation_conj D (Yc X k)).symm.trans (congrArg ζ (compactAdjoint_real k X))
  obtain ⟨H, hs, hp, hi, hsym⟩ := exists_originalCompactReferenceForm_of_scalarEvaluation
    S.coaction ε₀ Δ (fun X k ↦ ζ (Yc X k)) hsep hscalar hreal
  exact ⟨F, Δ, H, hco, hF, ha, hcov, hs, hp, hi, hsym⟩

end ClassicalFPP.SectionFour
