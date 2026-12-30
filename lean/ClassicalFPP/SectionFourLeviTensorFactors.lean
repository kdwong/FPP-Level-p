import ClassicalFPP.SectionFourOriginalLeviFactorization

/-! Hermitian tensor factors, specialized to the original graded Levi. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups WithConv TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

section AbstractFactors
variable {A A₁ A₂ g g₁ g₂ : Type}
  [CommRing A] [HopfAlgebra ℝ A]
  [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℂ g]
  [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing g₂] [LieAlgebra ℂ g₂]

/-- Tensor factorization with the coefficient algebras and Lie algebras fixed. -/
structure HermitianLeviTensorFactors
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation]
    (P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁) [P₁.Presentation]
    (P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂) [P₂.Presentation]
    (Γ : PairConjugation P) (Γ₁ : PairConjugation P₁) (Γ₂ : PairConjugation P₂)
    (φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (j : g₁ × g₂ →ₗ⁅ℂ⁆ g) (M : Representations.{0} P) where
  b : M.InvariantHermitianForm Γ
  b_nondegenerate : b.toForm.Nondegenerate
  Y : Representations.{0} P₁
  W : Representations.{0} P₂
  Y_harishChandra : Y.IsHarishChandra
  Y_irreducible : Y.IsIrreducible
  W_harishChandra : W.IsHarishChandra
  W_irreducible : W.IsIrreducible
  HY : Y.InvariantHermitianForm Γ₁
  HW : W.InvariantHermitianForm Γ₂
  HY_ne_zero : HY.toForm ≠ 0
  HW_ne_zero : HW.toForm ≠ 0
  E : letI := productRationalTensor Y.coaction W.coaction
    letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
    Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y.V ⊗[ℂ] W.V) M.V
  E_bijective :
    letI := productRationalTensor Y.coaction W.coaction
    letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
    Function.Bijective E
  E_lie :
    letI := productRationalTensor Y.coaction W.coaction
    letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
    ∀ (z : g₁) (t : g₂) (y : Y.V) (w : W.V),
      E (Y.action z y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] W.action t w) =
        M.action (j (z, t)) (E (y ⊗ₜ[ℂ] w))
  E_form :
    letI := productRationalTensor Y.coaction W.coaction
    letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
    ∀ (y y' : Y.V) (w w' : W.V),
      b.toForm (E (y ⊗ₜ[ℂ] w)) (E (y' ⊗ₜ[ℂ] w')) =
        HY.toForm y y' * HW.toForm w w'

private theorem tensorFactors_of_decomposition
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation]
    (P₁ : GKCoordinates (ℂ ⊗[ℝ] A₁) g₁) [P₁.Presentation]
    (P₂ : GKCoordinates (ℂ ⊗[ℝ] A₂) g₂) [P₂.Presentation]
    (Γ : PairConjugation P) (Γ₁ : PairConjugation P₁) (Γ₂ : PairConjugation P₂)
    (φ : (ℂ ⊗[ℝ] A) →ₗc[ℂ] (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)))
    (j : g₁ × g₂ →ₗ⁅ℂ⁆ g) (M : Representations.{0} P)
    (hM : M.IsIrreducible)
    (b : M.InvariantHermitianForm Γ) (hb : b.toForm.Nondegenerate)
    {Δ : PairConjugation P} (K : M.InvariantHermitianForm Δ)
    (hK : K.toForm = b.toForm)
    (h : K.toForm ≠ 0 →
      ∃ (Y : Representations.{0} P₁) (W : Representations.{0} P₂),
        Y.IsHarishChandra ∧ Y.IsIrreducible ∧ W.IsHarishChandra ∧ W.IsIrreducible ∧
        ∃ (HY : Y.InvariantHermitianForm Γ₁) (HW : W.InvariantHermitianForm Γ₂),
          HY.toForm ≠ 0 ∧ HW.toForm ≠ 0 ∧
          letI := productRationalTensor Y.coaction W.coaction
          letI := corestrictRationalComodule (C := ℂ ⊗[ℝ] A) (D := ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) φ M.coaction
          ∃ E : Hom ℂ (ℂ ⊗[ℝ] (A₁ ⊗[ℝ] A₂)) (Y.V ⊗[ℂ] W.V) M.V, Function.Bijective E ∧
            (∀ z t y w, E (Y.action z y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] W.action t w) =
              M.action (j (z,t)) (E (y ⊗ₜ[ℂ] w))) ∧
            ∀ y y' w w', K.toForm (E (y ⊗ₜ[ℂ] w)) (E (y' ⊗ₜ[ℂ] w')) =
              HY.toForm y y' * HW.toForm w w') :
    Nonempty (HermitianLeviTensorFactors P P₁ P₂ Γ Γ₁ Γ₂ φ j M) := by
  letI : Nontrivial M.V := hM.1
  have hKne : K.toForm ≠ 0 := by
    rw [hK]
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : M.V)
    exact hv (hb.1 v (by intro w; rw [hz]; rfl))
  obtain ⟨Y, W, hYhc, hYirr, hWhc, hWirr, HY, HW, hHY, hHW, E, hE, hLie, hForm⟩ :=
    h hKne
  refine ⟨{
    b := b
    b_nondegenerate := hb
    Y := Y
    W := W
    Y_harishChandra := hYhc
    Y_irreducible := hYirr
    W_harishChandra := hWhc
    W_irreducible := hWirr
    HY := HY
    HW := HW
    HY_ne_zero := hHY
    HW_ne_zero := hHW
    E := E
    E_bijective := hE
    E_lie := hLie
    E_form := ?_ }⟩
  intro y y' w w'
  simpa only [hK] using hForm y y' w w'

end AbstractFactors


private local instance tensorFactorsRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance tensorFactorsComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

section GenericFactors

variable {m p q : ℕ} (c : Fin m → ℝ) (e : Fin m ≃ Fin p ⊕ Fin q)
  (hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
  (Γ : PairConjugation (originalGradedLeviPair m c))
  (M : Representations.{0} (originalGradedLeviPair m c))

local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr

/-- A Hermitian tensor factorization of an actual original Levi module. -/
abbrev LeviTensorFactors :=
  HermitianLeviTensorFactors (originalGradedLeviPair m c)
    (originalGradedLeviPair p (c₁)) (originalGradedLeviPair q (c₂))
    Γ (originalGradedLeviPairConjugation p (c₁))
    (originalGradedLeviPairConjugation q (c₂))
    (compactLeviProductComplexHopfEquiv c e hsep).toBialgHom.toCoalgHom
    (contentLeviProductLieJoin c e) M


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

/-- The graded Levi tensor product factors a nondegenerate form with the same values. -/
theorem LeviTensorFactors.nonempty_of_form
    (habs : ∀ i j, |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|)
    (hM : M.IsIrreducible) (hfin : HasFiniteMultiplicities M.coaction)
    (b : M.InvariantHermitianForm Γ) (hb : b.toForm.Nondegenerate)
    (K : M.InvariantHermitianForm (originalGradedLeviPairConjugation m c))
    (hK : K.toForm = b.toForm) : Nonempty (LeviTensorFactors c e hsep Γ M) := by
  exact tensorFactors_of_decomposition (originalGradedLeviPair m c)
    (originalGradedLeviPair p (c₁)) (originalGradedLeviPair q (c₂))
    Γ (originalGradedLeviPairConjugation p (c₁)) (originalGradedLeviPairConjugation q (c₂))
    (compactLeviProductComplexHopfEquiv c e hsep).toBialgHom.toCoalgHom
    (contentLeviProductLieJoin c e) M hM b hb K hK
    (originalGradedLevi_hermitian_tensor_factorization c e hsep habs M hM hfin K)

end GenericFactors
end ClassicalFPP.SectionFour
