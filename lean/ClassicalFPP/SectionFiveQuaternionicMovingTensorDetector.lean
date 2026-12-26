import ClassicalFPP.SectionFiveQuaternionicMovingTensorEvaluation
import ClassicalFPP.SectionFiveQuaternionicOriginalSplitDetection
import ClassicalFPP.TensorAdjointHighestDetection
import ClassicalFPP.TensorLieAdjoint

/-! The actual moving evaluation detects the prescribed irreducible highest constituent. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

namespace ClassicalFPP.SectionFive
attribute [local instance] LieRing.ofAssociativeRing

variable (n m : ℕ) (η : CompactType (quaternionicCompactCoordinateAlgebra (n + 1)))
local notation "s" => n + 1
local notation "g" => LieAlgebra.Symplectic.sp (Fin s) ℂ
local notation "h" => minusculeCartan (I := Fin s)
local notation "V" => (Fin η.dim → ℂ)
local notation "E₁" => (Fin (s + m) ⊕ Fin (s + m) → ℂ)
local notation "E₂" => (Fin s ⊕ Fin s → ℂ)
private local instance : IsKilling ℝ
    (quaternionicSymplecticRealLie (signaturePlaneSign (Fin (s + m)) (Fin s))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance typeComodule :
    TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra s) V := η.action
private local instance typeLieRing : LieRingModule g V :=
  LieRingModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance typeLieModule : LieModule ℂ g V :=
  LieModule.compLieHom V ((lieAction V).comp
    (quaternionicCompactDefiningLieEquiv s).symm.toLieHom)
private local instance definingLieRing : LieRingModule g E₂ :=
  LieRingModule.compLieHom E₂ minusculeDefiningLieHom
private local instance definingLieModule : LieModule ℂ g E₂ :=
  LieModule.compLieHom E₂ minusculeDefiningLieHom

private local instance coordinateCore (r : ℕ) :
    InnerProductSpace.Core ℂ (Fin r ⊕ Fin r → ℂ) :=
  positiveHermitianCore (finiteCoordinateHermitianForm (Fin r ⊕ Fin r))
    (finiteCoordinateHermitianForm_symm _) (finiteCoordinateHermitianForm_positive _)
private local instance coordinateNormed (r : ℕ) :
    NormedAddCommGroup (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
private local instance coordinateSeminormed (r : ℕ) :
    SeminormedAddCommGroup (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
private local instance coordinateInner (r : ℕ) :
    InnerProductSpace ℂ (Fin r ⊕ Fin r → ℂ) :=
  InnerProductSpace.ofCore inferInstance

/-- A highest coefficient of the inducing quotient and the already proved
moving projection construct the required nonzero ORIGINAL evaluation on an
irreducible constituent of the canonical shifted highest weight. -/
theorem originalCompactType_exists_nonzero_moving_evaluation
    (μ : Weight s) (hμ : Antitone μ) (v : V)
    (hv : IsHighestWeightVector h (minusculePositiveAlgebra n)
      (minusculeRowWeight (fun j ↦ (μ j : ℂ))) v)
    (I : Finset (Fin s)) (hI : I.Nonempty) (hdeg : ∀ i ∈ I, μ i ≤ 1)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (f : V →ₗ[ℂ] Z)
    (p : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hs : p.IsSymm)
    (hp : ∀ u : V, u ≠ 0 → 0 < (p u u).re)
    (ha : ∀ X : g, ∀ u w : V, p ⁅X, u⁆ w = p u ⁅compactSymplecticAdjoint X, w⁆)
    (l : Z →ₗ[ℂ] ℂ) (hl : ∀ u : V, l (f u) = p v u) :
    ∃ σ : Fin s ⊕ Fin s,
      (Antitone (minusculeShift μ σ) ∧ ∀ j, 0 ≤ minusculeShift μ σ j) ∧
      (if ∃ i ∈ I, μ i = 1 then
        ∃ R, σ = .inr R ∧ μ R = 1 ∧ ∀ j, R < j → μ j ≠ 1
       else ∃ R, σ = .inl R ∧ μ R = 0 ∧ ∀ j, j < R → μ j ≠ 0) ∧
      ∃ t : V ⊗[ℂ] E₂, IsHighestWeightVector h (minusculePositiveAlgebra n)
        (minusculeRowWeight (fun j ↦ (μ j : ℂ)) + minusculeSignedWeight σ) t ∧
        LieModule.IsIrreducible ℂ g (LieSubmodule.lieSpan ℂ g {t}) ∧
        (quaternionicMovingTensorEvaluation s m I f).comp
          (TensorProduct.map (LinearMap.id : E₁ →ₗ[ℂ] E₁)
            (LieSubmodule.lieSpan ℂ g {t}).toSubmodule.subtype) ≠ 0 := by
  letI : InnerProductSpace.Core ℂ V := positiveHermitianCore p hs hp
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have hV : ∀ X : g, ∀ u w : V, ⟪⁅X, u⁆, w⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, w⁆⟫_ℂ := ha
  have hE : ∀ X : g, ∀ u w : E₂, ⟪⁅X, u⁆, w⟫_ℂ = ⟪u, ⁅compactSymplecticAdjoint X, w⁆⟫_ℂ := by
    intro X u w
    change finiteCoordinateHermitianForm (Fin s ⊕ Fin s) (X.val.mulVec u) w =
      finiteCoordinateHermitianForm (Fin s ⊕ Fin s) u (X.val.conjTranspose.mulVec w)
    exact finiteCoordinateHermitianForm_mulVec _ X.val u w
  obtain ⟨σ, hσ, hchoice, t₀, ht₀, _, q, hqr, hqf, hql, hqa⟩ :=
    originalCompactType_exists_original_split_tensor_projection n η m μ hμ v hv I hI hdeg
  let z := quaternionicResidualSplitTensor s m (quaternionicMovingLineParameters I)
  let a : E₁ ⊗[ℂ] (V ⊗[ℂ] E₂) :=
    TensorProduct.map LinearMap.id ((TensorProduct.mk ℂ V E₂) v) z
  have hcoef (w : E₁ ⊗[ℂ] (V ⊗[ℂ] E₂)) :
      l (quaternionicMovingTensorEvaluation s m I f w) = ⟪a, w⟫_ℂ := by
    rw [quaternionicMovingTensorEvaluation_eq_reordered]
    exact tensorReorderedEvaluation_coefficient z v f l hl w
  have hqtt : q t₀ = t₀ := hqf t₀ (LieSubmodule.subset_lieSpan rfl)
  obtain ⟨ht, hne⟩ := tensorEvaluation_nonzero_on_adjoint_highest_constituent
    compactSymplecticAdjoint (tensor_lie_adjoint compactSymplecticAdjoint hV hE)
    h (minusculePositiveAlgebra n) _ t₀ ht₀ q hql hqr hqtt
    (quaternionicMovingTensorEvaluation s m I f) l a hcoef hqa
  exact ⟨σ, hσ, hchoice, q.adjoint t₀, ht,
    isIrreducible_lieSpan_symplectic_highest _ _ ht, hne⟩

end ClassicalFPP.SectionFive
