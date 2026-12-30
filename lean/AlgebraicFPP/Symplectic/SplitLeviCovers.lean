import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourContentLeviProductLie
import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.SectionFourContentLeviProductCompatibility
import ClassicalFPP.SectionFourCompactLeviRealPoints
import ClassicalFPP.SectionFourOriginalCompactConnected
import AlgebraicFPP.AlgebraicCover
import AlgebraicFPP.CompactRealization

/-! Compact realizations and the two-factor covering of an original
split symplectic Levi. The compact coordinate map here is an isomorphism. -/

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification


open RationalComodule WithConv
open scoped OriginalCompactLeviRealPoints

def fixedPairCover {A g : Type} [CommRing A] [HopfAlgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates A g} [R : P.Presentation]
    {Γ γ : PairConjugation P} (h : Γ = γ) : SectionSeven.PairCover Γ γ where
  coordinates := BialgHom.id ℂ A
  injective := fun _ _ he ↦ he
  points := R.separates
  lie := LieEquiv.refl
  inclusion v := by rw [coordinateTangentMap_id] <;> rfl
  adjoint _ _ := rfl
  lie_conjugation _ := by subst γ; rfl
  compact_conjugation _ := by subst γ; rfl

def gradedCompactRealization (n : ℕ) (c : Fin n → ℝ) :
    ABPTV.CompactRealization (compactLeviCoordinateAlgebra n c) where
  K := originalCompactLeviMatrixGroup n c ℝ
  point := (compactLeviPointsEquiv n c ℝ).symm.toMonoidHom
  separating := compactLeviRealPointHom_separating n c
  regular := continuous_compactLeviRealPointHom_evaluation n c

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
  (h : ∀ i j, |c (e.symm (.inl i))| ≠ |c (e.symm (.inr j))|)
local notation "u" => c ∘ e.symm ∘ Sum.inl
local notation "v" => c ∘ e.symm ∘ Sum.inr
local notation "P" => originalGradedLeviPair n c
local notation "P₁" => originalGradedLeviPair p (u)
local notation "P₂" => originalGradedLeviPair q (v)
local notation "sep" => fun i j hij ↦ h i j (congrArg abs hij)
local notation "φ" => compactLeviProductComplexHopfEquiv c e (sep)
local notation "prodP" => productPairCoordinates (P₁) (P₂)

def gradedProductCover : AlgebraicCover (P) (prodP) where
  coordinates := (φ).toBialgHom
  injective := (φ).injective
  points := by
    intro x y hxy
    apply (φ).symm.injective
    apply (gradedCompactRealization n c).algebraicPoints
    intro t
    exact hxy (t.comp (φ).symm.toBialgHom.toAlgHom)
  lie := contentLeviProductLieEquiv c e h
  inclusion z := originalGradedLevi_product_inclusion c e (sep) z
  adjoint k x := originalGradedLevi_product_adjoint_atPoint c e (sep) (toConv k) x

end ClassicalFPP.SectionFour
