import AlgebraicFPP.ProductPresentation
import ClassicalFPP.SectionFourContentLeviProductCompatibility
import ClassicalFPP.SectionFourOriginalCompactConnected
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourCorestrictFiniteMultiplicities
import ClassicalFPP.SectionFourPairCoordinateHarishChandra

noncomputable section

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A" => compactLeviCoordinateAlgebra p (c₁)
local notation "B" => compactLeviCoordinateAlgebra q (c₂)
local notation "L" => compactLeviCoordinateAlgebra n c
local notation "U" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "Coord" => ℂ ⊗[ℝ] L
local notation "P" => originalGradedLeviPair n c
local notation "Pprod" => productPairCoordinates
  (originalGradedLeviPair p (c₁)) (originalGradedLeviPair q (c₂))

variable (hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))
local notation "Φ" => compactLeviProductComplexHopfEquiv c e hsep
local notation "J" => contentLeviProductLieJoin c e

include hsep

private theorem product_algebraicPointsSeparate :
    AlgebraicPointsSeparate U := by
  intro x y he
  apply (Φ).symm.injective
  apply compactLeviComplexAlgebraicPointsSeparate n c
  intro f
  exact he (f.comp (Φ).symm.toAlgEquiv.toAlgHom)

/-- Express a module for the original Levi on the product pair, keeping
the underlying space, with its actual Lie and compact actions. -/
def originalGradedLeviProductModule (X : Representations.{0} (P)) : Representations.{0} (Pprod) :=
  pairCoordinateTransport (P) (Pprod) (Φ).toBialgHom (J)
    (fun D ↦ originalGradedLevi_product_inclusion c e hsep D)
    (fun k Z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (toConv k) Z)
    (product_algebraicPointsSeparate c e hsep) X

/-- The product decomposition of the actual Levi transports modules
and their morphisms in both directions on the original vector spaces. -/
def originalGradedLeviProductEquivalence
    (habs : ∀ (i : Fin p) (j : Fin q), |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|) :
    Representations.{0} (P) ≌ Representations.{0} (Pprod) :=
  pairCoordinateEquivalenceOfIso (P) (Pprod) (product_algebraicPointsSeparate c e hsep)
    (Φ) (contentLeviProductLieEquiv c e habs)
    (fun D ↦ originalGradedLevi_product_inclusion c e hsep D)
    (fun k Z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (toConv k) Z)

theorem originalGradedLeviProductEquivalence_inverse_admissibility
    (habs : ∀ (i : Fin p) (j : Fin q), |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|)
    (Y : Representations.{0} (Pprod)) (hY : Y.IsHarishChandra) (hI : Y.IsIrreducible) :
    let W := (originalGradedLeviProductEquivalence c e hsep habs).inverse.obj Y
    W.IsHarishChandra ∧ W.IsIrreducible :=
  pairCoordinateEquivalenceOfIso_inverse_admissibility (P) (Pprod)
    (product_algebraicPointsSeparate c e hsep) (Φ) (contentLeviProductLieEquiv c e habs)
    (fun D ↦ originalGradedLevi_product_inclusion c e hsep D)
    (fun k Z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (toConv k) Z) Y hY hI

/-- The same product coordinates after identifying the two restricted
gradings with the specified factor gradings. -/
def originalGradedLeviProductAdmissibleEquivalenceOn
    (habs : ∀ (i : Fin p) (j : Fin q), |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|)
    (d₁ : Fin p → ℝ) (d₂ : Fin q → ℝ) (h₁ : c₁ = d₁) (h₂ : c₂ = d₂) :
    {T : Representations.{0} (P) ≌ Representations.{0}
      (productPairCoordinates (originalGradedLeviPair p d₁) (originalGradedLeviPair q d₂)) //
      ∀ Y, Y.IsHarishChandra → Y.IsIrreducible →
        (T.inverse.obj Y).IsHarishChandra ∧ (T.inverse.obj Y).IsIrreducible} := by
  subst d₁
  subst d₂
  exact ⟨originalGradedLeviProductEquivalence c e hsep habs,
    originalGradedLeviProductEquivalence_inverse_admissibility c e hsep habs⟩

theorem originalGradedLeviProductModule_atPoint (X : Representations.{0} (P))
    (f : U →ₐ[ℂ] ℂ) (v : X.V) :
    @atPoint U X.V _ _ _ _ f (originalGradedLeviProductModule c e hsep X).coaction v =
      @atPoint Coord X.V _ _ _ _ (f.comp (Φ).toAlgEquiv.toAlgHom) X.coaction v := by
  unfold originalGradedLeviProductModule
  rw [pairCoordinateTransport_coaction]
  have h := @pairCoordinate_corestrict_atPoint Coord U _ _ _ _ (Φ).toBialgHom X.V _ _ X.coaction f v
  have hcomp : f.comp (Φ).toBialgHom.toAlgHom = f.comp (Φ).toAlgEquiv.toAlgHom :=
    AlgHom.ext (fun _ ↦ rfl)
  exact h.trans (congrArg (fun k : Coord →ₐ[ℂ] ℂ ↦ @atPoint Coord X.V _ _ _ _ k X.coaction v) hcomp)

theorem originalGradedLeviProductModule_irreducible (X : Representations.{0} (P))
    (hX : X.IsIrreducible)
    (habs : ∀ (i : Fin p) (k : Fin q), |c (e.symm (.inl i))| ≠ |c (e.symm (.inr k))|) :
    (originalGradedLeviProductModule c e hsep X).IsIrreducible := by
  unfold originalGradedLeviProductModule
  exact pairCoordinateTransport_irreducible (P) (Pprod) (Φ).toBialgHom (J)
    (fun D ↦ originalGradedLevi_product_inclusion c e hsep D)
    (fun k Z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (toConv k) Z)
    (product_algebraicPointsSeparate c e hsep) X hX (Φ).injective
    (contentLeviProductLieEquiv c e habs).surjective

/-- The change to the product coordinates retains finite compact multiplicities. -/
theorem originalGradedLeviProductModule_finiteMultiplicities (X : Representations.{0} (P))
    (hX : HasFiniteMultiplicities X.coaction) :
    HasFiniteMultiplicities (originalGradedLeviProductModule c e hsep X).coaction := by
  unfold originalGradedLeviProductModule
  rw [pairCoordinateTransport_coaction]
  exact @corestrict_finiteMultiplicities_of_bialgEquiv L (A ⊗[ℝ] B) X.V _ _ _ _ _ _
    Φ X.coaction hX

theorem originalGradedLeviProductModule_admissible (X : Representations.{0} (P))
    (hX : X.IsHarishChandra) : HasFiniteMultiplicities (originalGradedLeviProductModule c e hsep X).coaction :=
  originalGradedLeviProductModule_finiteMultiplicities c e hsep X (X.admissible hX)

end ClassicalFPP.SectionFour
