import AlgebraicFPP.Symplectic.TransportProductForm
import ClassicalFPP.SectionFourContentLeviProductHermitian
import ClassicalFPP.SectionFourReductiveProductHermitian
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourCharacterTwistTypes

/-! Hermitian tensor factorization on the original content Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate
open scoped ClassicalFPP.SectionFour.OriginalCompactLeviRealPoints

set_option quotPrecheck false
set_option maxHeartbeats 980000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

universe u

attribute [local instance] LieRing.ofAssociativeRing

/-- Twisting by a pair character preserves every finite compact
multiplicity; the assertion concerns all simple rational compact types. -/
theorem pairCharacterTwist_hasFiniteMultiplicities
    {A g : Type u} [CommRing A] [HopfAlgebra ℝ A]
    [LieRing g] [LieAlgebra ℂ g]
    {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation]
    (χ : PairCharacter P) (X : Representations.{u} P) (h : HasFiniteMultiplicities X.coaction) :
    HasFiniteMultiplicities (pairCharacterTwist χ X).coaction := by
  rw [pairCharacterTwist_coaction]
  intro m τ hs
  exact characterTwist_finiteMultiplicities χ.value X.coaction
    (fun σ ↦ h σ.dim σ.action σ.simple) ⟨m, τ, hs⟩

set_option backward.isDefEq.respectTransparency.types true

private local instance factorizationRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance factorizationComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A₁" => compactLeviCoordinateAlgebra p (c₁)
local notation "A₂" => compactLeviCoordinateAlgebra q (c₂)
local notation "P" => originalGradedLeviPair n c
local notation "P₁" => originalGradedLeviPair p (c₁)
local notation "P₂" => originalGradedLeviPair q (c₂)
local notation "Γ" => originalGradedLeviPairConjugation n c
local notation "Γ₁" => originalGradedLeviPairConjugation p (c₁)
local notation "Γ₂" => originalGradedLeviPairConjugation q (c₂)

variable (hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
  (habs : ∀ (i : Fin p) (j : Fin q), |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|)

private theorem fixed_compact_point (r : ℕ) (d : Fin r → ℝ) (k : originalCompactLeviMatrixGroup r d ℝ) :
    (originalGradedLeviPairConjugation r d).coordinate.point (compactLeviRealPointHom r d k) =
      compactLeviRealPointHom r d k := by
  rw [originalGradedLeviPairConjugation_coordinate]
  exact compactLeviRealPointHom_fixed r d k

private theorem product_coaction_for_factorization (X : Representations.{0} (P)) :
    (originalGradedLeviProductModule c e hsep X).coaction = corestrictRationalComodule
      (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
      (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
      (compactLeviProductComplexHopfEquiv c e hsep).toBialgHom.toCoalgHom X.coaction := by
  unfold originalGradedLeviProductModule
  rw [pairCoordinateTransport_coaction]

include habs

/-- The actual original Levi representation is a rational tensor product
of irreducible factors, and its actual invariant Hermitian form is the
tensor product of the two factor forms. All compact point conditions
follow from the original real compact groups. -/
theorem originalGradedLevi_hermitian_tensor_factorization
    (X : Representations.{0} (P)) (hX : X.IsIrreducible) (hfin : HasFiniteMultiplicities X.coaction)
    (H : X.InvariantHermitianForm (Γ)) (hH : H.toForm ≠ 0) :
    let T := originalGradedLeviProductModule c e hsep X
    ∃ (Y : Representations.{0} (P₁)) (W : Representations.{0} (P₂)),
      Y.IsHarishChandra ∧ Y.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
      ∃ (HY : Y.InvariantHermitianForm (Γ₁)) (HW : W.InvariantHermitianForm (Γ₂)),
        HY.toForm ≠ 0 ∧ HW.toForm ≠ 0 ∧
        letI := productRationalTensor Y.coaction W.coaction
        letI := corestrictRationalComodule
          (C := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
          (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂))
          (compactLeviProductComplexHopfEquiv c e hsep).toBialgHom.toCoalgHom X.coaction
        ∃ F : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y.V ⊗[ℂ] W.V) X.V,
          Function.Bijective F ∧
          (∀ z t y w, F (Y.action z y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] W.action t w) =
            T.action (z, t) (F (y ⊗ₜ[ℂ] w))) ∧
          ∀ y y' w w', H.toForm (F (y ⊗ₜ[ℂ] w)) (F (y' ⊗ₜ[ℂ] w')) =
            HY.toForm y y' * HW.toForm w w' := by
  intro T
  exact reductiveProduct_factorization_at_coaction
    (Q₁ := P₁) (Q₂ := P₂)
    (Γ₁) (Γ₂) (originalGradedLeviProductConjugation c e hsep habs)
    (originalGradedLeviProductConjugation_compatible c e hsep habs)
    T (originalGradedLeviProductModule_irreducible c e hsep X hX habs)
    (originalGradedLeviProductModule_finiteMultiplicities c e hsep X hfin)
    _ (product_coaction_for_factorization c e hsep X)
    H.toForm hH (exists_originalGradedLeviProductForm c e hsep habs X H)
    (compactLeviRealPointHom p (c₁)) (compactLeviRealPointHom q (c₂))
    (compactLeviRealPointHom_separating p (c₁)) (compactLeviRealPointHom_separating q (c₂))
    (continuous_compactLeviRealPointHom_evaluation p (c₁))
    (continuous_compactLeviRealPointHom_evaluation q (c₂))
    (fixed_compact_point p (c₁))

end ClassicalFPP.SectionFour
