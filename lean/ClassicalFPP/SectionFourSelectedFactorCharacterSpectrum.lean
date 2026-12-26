import ClassicalFPP.SectionFourContentTransformSelectedSpectralGap

/-! The full signed spectrum at any proved character of the same selected factor. -/

noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups CategoryTheory
open ClassicalFPP.RationalComodule
open scoped TensorProduct Classical

set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable (n : ℕ) (μ : Fin n → ℤ) (hμ : Antitone μ) (F : ℝ → ℝ)
  (hmono : Monotone F) (hodd : ∀ x, F (-x) = -F x)
  (hs : F ∘ signedContent μ ≠ 0) (a : ℝ) (ha : 0 < a)
local notation "c" => F ∘ signedContent μ
local notation "Q" => contentTransformParabolic n μ hμ F hmono hodd hs
local notation "C" => contentTransformBottomLayerCartan n μ hμ F hmono hodd hs
local notation "p" => (contentLevelIndexSet c a).card
local notation "q" => (contentLevelIndexSet c (-a)).card
local notation "m" => p + q
local notation "axes" => contentLocalProductAxes c a ha
local notation "t" => c ∘ (axes).symm ∘ Sum.inl
local notation "P₁" => originalGradedLeviPair m (t)
local notation "χ" => originalGradedCommonDeterminantCharacter n c
local notation "order" => contentLocalNativeHeightOrder c a ha μ hμ
local notation "b" => originalNativeFullWeightBasis n
local notation "δ" => contentLevelDelta c a

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  (X : HarishChandraAction (originalSymplecticCartanPair n) V)
  (I : BottomLayerInput (contentTransformBottomLayerCartan n μ hμ F hmono hodd hs) X)
  (h23 : Theorem23Statement (originalSymplecticCartanPair n))
local notation "Z" => I.selectedLevi h23
local notation "Ψ" => (Z).parameter + (Q).rhoU
local notation "Factors" => ContentTransformSelectedLeviFactors n μ hμ F hmono hodd hs (C) X I h23 a ha

/-- The actual selected tensor isomorphism gives signed coordinates for
any proved full infinitesimal character of that same representation. -/
theorem contentTransformSelectedFactor_signed_ambient_spectrum_at
    (lam : Module.Dual ℂ (Q).C.h)
    (hZ : (Q).HasLeviInfinitesimalCharacter (Z).inducing lam)
    (S : Factors) (U : UnitarySignatureContext (P₁) p q)
    (hγ : U.conjugation = originalGradedLeviPairConjugation m (t))
    (hU : (contentLocalNativeUnitaryMatrixCoordinates c a ha U hγ).RealizesBlockData)
    (d : UnitaryBlockDatum p q) (hd : d.IsValid) (e : U.representation d ≅ S.Y) :
    ∃ row : Fin m → ℝ, (List.ofFn row).Perm d.signedCoordinateList ∧
      ∃ π : Equiv.Perm (Fin m), ∀ i,
        (compactFactorSigns p q ((order) (π i)) : ℂ) *
          (b).repr (lam + (Q).rhoU) ((axes).symm (.inl ((order) (π i)))) = ((row i - δ : ℝ) : ℂ) := by
  let hsep : ∀ (i : Fin m) (j : Fin (contentLocalComplementSet c a).card),
      c ((axes).symm (.inl i)) ≠ c ((axes).symm (.inr j)) :=
    fun i j hij ↦ contentLocalProductAxes_abs_disjoint c a ha i j (congrArg abs hij)
  let φ := compactLeviProductComplexHopfEquiv c (axes) hsep
  letI := productRationalTensor S.Y.coaction S.W.coaction
  letI := corestrictRationalComodule
    («C» := ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c)
    («D» := ℂ ⊗[ℝ] (compactLeviCoordinateAlgebra m (t) ⊗[ℝ]
      compactLeviCoordinateAlgebra (contentLocalComplementSet c a).card
        (c ∘ (axes).symm ∘ Sum.inr))) φ.toBialgHom.toCoalgHom
    (pairCharacterTwist χ (Z).inducing).coaction
  letI : Nontrivial S.Y.V := S.Y_irreducible.1
  letI : Nontrivial S.W.V := S.W_irreducible.1
  obtain ⟨y, hy⟩ := exists_ne (0 : S.Y.V)
  obtain ⟨w, hw⟩ := exists_ne (0 : S.W.V)
  have hLie (x : originalRotationLeviLie m (t)) (y : S.Y.V) (w : S.W.V) :
      S.E (S.Y.action x y ⊗ₜ[ℂ] w) =
        (pairCharacterTwist χ (Z).inducing).action (contentLeviProductLieJoin c (axes) (x, 0))
          (S.E (y ⊗ₜ[ℂ] w)) := by
    have he := S.E_lie x 0 y w
    change S.E (S.Y.action x y ⊗ₜ[ℂ] w + y ⊗ₜ[ℂ] S.W.action 0 w) =
      (pairCharacterTwist χ (Z).inducing).action (contentLeviProductLieJoin c (axes) (x, 0))
        (S.E (y ⊗ₜ[ℂ] w)) at he
    simpa only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] using he
  exact contentTransformFactor_signed_ambient_spectrum n μ hμ F hmono hodd hs a ha
    (Z).inducing lam hZ S.Y S.E.toLinearMap S.E_bijective.1
    hLie w hw y hy U hγ hU d hd e


end ClassicalFPP.SectionFour
