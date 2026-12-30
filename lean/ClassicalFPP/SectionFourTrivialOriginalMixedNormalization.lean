import ClassicalFPP.SectionFourTrivialSplitMixedFibre
import ClassicalFPP.SectionFourTrivialSplitMixedTrace
import ClassicalFPP.SectionFourTrivialSplitTraceCoordinates
import ClassicalFPP.SectionThreeAlgebraicMixedPairing
import ClassicalFPP.SectionFourOriginalCompactAlgebraicSemisimple
import ClassicalFPP.SectionFourTrivialAssociatedParameters
import ClassicalFPP.SectionFourTrivialCompactPicture
import ClassicalFPP.OrdinaryInductionAffineAction

noncomputable section

set_option quotPrecheck false

open Matrix LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule Representation WithConv CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ} {J : Type} [Fintype J] (d : Fin n → ℝ) (l : J → ℝ)

local notation "G" => LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "K₀" => compactSymplecticCoordinateAlgebra n
local notation "A" => ℂ ⊗[ℝ] K₀
local notation "P" => originalSymplecticCartanPair n
local notation "K" => WithConv (K₀ →ₐ[ℝ] ℝ)
local notation "κ" => complexPointHom K₀
local notation:max "ρ" c:arg => ((pointRepresentation c).comp κ)
local notation "q" => lemma47SplitParabolicMatrixLie (S := ℝ) d
local notation:max "rT" Y:arg => lemma47SplitRealParabolicTangent d Y

/-- The invariant mixed form together with its positive compact normalization. -/
def HasOriginalMixedNormalization (X Y : Representations.{0} (P).pairCoordinates) : Prop :=
  let ρX := ρ X.coaction
  let ρY := ρ Y.coaction
  ∃ (B : X.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ)
    (E : Representation.Equiv ρY ρX)
    (H₀ : Y.V →ₗ⋆[ℂ] Y.V →ₗ[ℂ] ℂ),
    B.SeparatingLeft ∧ H₀.IsSymm ∧ (∀ x ≠ 0, 0 < (H₀ x x).re) ∧
    (∀ x y, B (E x) y = H₀ x y) ∧
    (∀ k x y, B (ρX k x) (ρY k y) = B x y) ∧
    ∀ (U : G) x y,
      B (X.action ((1 : ℂ) ⊗ₜ[ℝ] U) x) y +
        B x (Y.action ((1 : ℂ) ⊗ₜ[ℝ] U) y) = 0

set_option maxHeartbeats 1380000 in
set_option cleanup.letToHave false in
theorem hasOriginalMixedNormalization_of_parabolicTrace
    (X Y : Representations.{0} (P).pairCoordinates)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (εX : X.V →ₗ[ℂ] V) (εY : Y.V →ₗ[ℂ] V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hs : b.IsSymm) (hb : ∀ v ≠ 0, 0 < (b v v).re)
    (E : Representation.Equiv (ρ Y.coaction) (ρ X.coaction))
    (hE : ∀ y, εX (E y) = εY y)
    (hsep : ∀ x, (∀ k : K, εX (ρ X.coaction k x) = 0) → x = 0)
    (hpairing : ∀ (U : q) x y,
      b (εX (X.action (rT U).val x)) (εY y) + b (εX x) (εY (Y.action (rT U).val y)) =
        (LinearMap.trace ℝ q (LieAlgebra.ad ℝ q U) : ℂ) * b (εX x) (εY y)) :
    HasOriginalMixedNormalization X Y := by
  let Γ := originalSymplecticPairConjugation n
  let hκ := compactOriginalRealPoints_separating_family n
  let hA := compactCoordinateAlgebraicPointsSeparate n
  obtain ⟨Λ, hΛ₁, hΛtr, hΛreal, hΛpos⟩ := exists_originalCompactPositiveCoordinateFunctional n
  have hfix (k : K) : Γ.coordinate.point (κ k) = κ k :=
    complexificationConjugation_fixed_realPoint k.ofConv
  have hleft := (compactCoordinateFunctional_convolution (fun k ↦ κ k) hκ Λ hΛ₁ hΛtr).1
  let B := GKCoordinates.algebraicMixedEvaluationForm X Y Γ.coordinate hA εX εY b Λ
  have he' (x : X.V) : εY (E.symm x) = εX x :=
    (hE (E.symm x)).symm.trans (congrArg εX (E.apply_symm_apply x))
  obtain ⟨H, hHs, hHp, hBnorm, hBleft, hBK⟩ :=
    GKCoordinates.algebraicMixedEvaluationForm_compact_normalization X Y Γ.coordinate hA
      εX εY b Λ κ hκ hfix (compactOriginalRealPoint_conjugate n)
      hΛtr hΛreal hΛpos hs hb hsep E.symm he'
  let H₀ := (H.comp E.toLinearEquiv.toLinearMap).compl₂ E.toLinearEquiv.toLinearMap
  refine ⟨B, E, H₀, hBleft, ⟨fun x y ↦ hHs.eq (E x) (E y)⟩,
    fun x hx ↦ hHp (E x) (fun h ↦ hx (E.injective (h.trans E.map_zero.symm))), ?_, hBK, ?_⟩
  · intro x y
    have h := hBnorm (E x) (E y)
    rw [E.symm_apply_apply] at h
    exact h
  · intro Z₀ x y
    obtain ⟨m, D, r, a, c, tr, hD, ha, hc, htr, hsplit, htrace⟩ :=
      exists_lemma47Split_traceCoordinates d
    choose Z hZ using fun k : K ↦ originalCompact_adjoint_real_tmul k Z₀
    refine GKCoordinates.algebraicMixedEvaluationForm_lieInvariant X Y Γ.coordinate hA
      εX εY b Λ (fun k : K ↦ κ k) hκ hfix hleft D hD
      (fun i W ↦ (P).adjoint_differential (D i) W) a c tr hsplit htrace
      ((1 : ℂ) ⊗ₜ[ℝ] Z₀) (fun i k ↦ ?_) (fun k u v ↦ ?_) x y
    · rw [hZ k]
      exact hc i (Z k)
    · dsimp only
      rw [hZ k, ha, htr]
      exact hpairing (r (Z k)) u v

end ClassicalFPP.SectionFour
