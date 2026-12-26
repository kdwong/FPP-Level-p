import ClassicalFPP.ProductInvariantCochains
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.RelativeProjectedBoundary
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.ProductCompactCartan

/-! Quotient and coefficient actions in the relative cochains of a product. -/

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (H : LieSubalgebra ℂ g) (L : LieSubalgebra ℂ h)
  (P₁ : PairCoordinates (ℂ ⊗[ℝ] A) g) (P₂ : PairCoordinates (ℂ ⊗[ℝ] B) h)
  (Q₁ : PairCoordinates (ℂ ⊗[ℝ] A) H) (Q₂ : PairCoordinates (ℂ ⊗[ℝ] B) L)
  (Q : PairCoordinates (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productSubalgebra H L))
  (hi₁ : (H.incl.toLinearMap.rTensor (ℂ ⊗[ℝ] A)).comp Q₁.adjoint.coact =
    P₁.adjoint.coact.comp H.incl.toLinearMap)
  (hi₂ : (L.incl.toLinearMap.rTensor (ℂ ⊗[ℝ] B)).comp Q₂.adjoint.coact =
    P₂.adjoint.coact.comp L.incl.toLinearMap)
  (hi : ((productSubalgebra H L).incl.toLinearMap.rTensor (ℂ ⊗[ℝ] (A ⊗[ℝ] B))).comp
    Q.adjoint.coact = (productPairCoordinates P₁ P₂).adjoint.coact.comp
      (productSubalgebra H L).incl.toLinearMap)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))

local notation "J" => productSubalgebra H L
local notation "P" => productPairCoordinates P₁ P₂
local notation "e" => productQuotientEquiv H.toSubmodule L.toSubmodule
local notation "D" => quotientAdjointComodule (J) (P) Q hi hC
local notation "D₁" => quotientAdjointComodule H P₁ Q₁ hi₁ hA
local notation "D₂" => quotientAdjointComodule L P₂ Q₂ hi₂ hB
local notation "Points" => WithConv ((ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐ[ℂ] ℂ)

/-- The quotient identification preserves the product compact action
required by the exterior decomposition of relative cochains. -/
theorem productQuotientAdjoint_atPoint (p : Points) (z : (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule)) :
    atPoint p.ofConv (transport (D) (e).symm) z =
      (atPoint (productPointEquiv A B p).1.ofConv (D₁) z.1,
        atPoint (productPointEquiv A B p).2.ofConv (D₂) z.2) := by
  obtain ⟨x, hx⟩ := H.toSubmodule.mkQ_surjective z.1
  obtain ⟨y, hy⟩ := L.toSubmodule.mkQ_surjective z.2
  have hz : z = e ((J).toSubmodule.mkQ (x, y)) := by
    change z = e ((H.toSubmodule.prod L.toSubmodule).mkQ (x, y))
    rw [productQuotientEquiv_mkQ]
    exact Prod.ext hx.symm hy.symm
  subst z
  letI := transport (D) (e).symm
  letI := (D)
  apply (e).symm.injective
  rw [← atPoint_natural p.ofConv ((e).symm.toLinearMap)
    (transportHom (D) (e).symm).map_coact, LinearEquiv.symm_apply_apply,
    atPoint_quotientAdjoint]
  apply (e).injective
  rw [LinearEquiv.apply_symm_apply]
  change (e) ((H.toSubmodule.prod L.toSubmodule).mkQ (atPoint p.ofConv (P).adjoint (x, y))) = _
  rw [product_adjoint_atPoint P₁ P₂, productQuotientEquiv_mkQ, productQuotientEquiv_mkQ,
    atPoint_quotientAdjoint H P₁ Q₁ hi₁ hA, atPoint_quotientAdjoint L P₂ Q₂ hi₂ hB]
  rfl

section Sections

variable (s : (g ⧸ H.toSubmodule) →ₗ[ℂ] g) (t : (h ⧸ L.toSubmodule) →ₗ[ℂ] h)

/-- Lifting each factor separately gives a section of the quotient
map of the product. -/
theorem productQuotient_section
    (hs : ∀ x, H.toSubmodule.mkQ (s x) = x) (ht : ∀ y, L.toSubmodule.mkQ (t y) = y)
    (z : (g × h) ⧸ (J).toSubmodule) :
    (J).toSubmodule.mkQ ((s.prodMap t) ((e) z)) = z := by
  apply (e).injective
  change (e) ((H.toSubmodule.prod L.toSubmodule).mkQ ((s.prodMap t) ((e) z))) = (e) z
  rw [productQuotientEquiv_mkQ, LinearMap.prodMap_apply, hs, ht]

/-- On the product of sections the projected bracket is the product
of the projected brackets. -/
theorem productQuotient_projectedBracket
    (b₁ : g →ₗ[ℂ] g →ₗ[ℂ] g) (b₂ : h →ₗ[ℂ] h →ₗ[ℂ] h)
    (x y : (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule)) :
    (e) (projectedBracket (J).toSubmodule.mkQ ((s.prodMap t).comp (e).toLinearMap)
      (productCochainBracket b₁ b₂) ((e).symm x) ((e).symm y)) =
    productCochainBracket (projectedBracket H.toSubmodule.mkQ s b₁)
      (projectedBracket L.toSubmodule.mkQ t b₂) x y := by
  change (e) ((H.toSubmodule.prod L.toSubmodule).mkQ
    (productCochainBracket b₁ b₂ ((s.prodMap t) ((e) ((e).symm x)))
      ((s.prodMap t) ((e) ((e).symm y))))) = _
  simp only [LinearEquiv.apply_symm_apply, productCochainBracket_apply, LinearMap.prodMap_apply,
    productQuotientEquiv_mkQ] <;> rfl

end Sections

end ClassicalFPP.LieCochain
