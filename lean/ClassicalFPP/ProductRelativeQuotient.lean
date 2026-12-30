import ClassicalFPP.ProductInvariantCochains
import ClassicalFPP.RelativeExteriorPair
import ClassicalFPP.RelativeProjectedBoundary
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.ProductCompactCartan

/-! Quotient and coefficient actions in the relative cochains of a product. -/

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 3600

namespace ClassicalFPP.LieCochain

universe u

private theorem transported_point_apply {A V W : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (p : A →ₐ[ℂ] ℂ) (d : TauCeti.Comodule ℂ A V) (e : V ≃ₗ[ℂ] W) (v : V) :
    atPoint p (transport d e.symm) (e v) = e (atPoint p d v) := by
  letI := d
  letI := transport d e.symm
  apply e.symm.injective
  refine (atPoint_natural p e.symm.toLinearMap (transportHom d e.symm).map_coact (e v)).symm.trans ?_
  exact (congrArg (atPoint p d) (e.symm_apply_apply v)).trans
    (e.symm_apply_apply (atPoint p d v)).symm

private theorem transported_point_ext {A V W G : Type u} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (p : A →ₐ[ℂ] ℂ) (d : TauCeti.Comodule ℂ A V) (e : V ≃ₗ[ℂ] W)
    (q : G → V) (hq : Function.Surjective q) (F : W → W) (z : W)
    (he : ∀ x : G, e (atPoint p d (q x)) = F (e (q x))) :
    atPoint p (transport d e.symm) z = F z := by
  obtain ⟨v, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := hq v
  exact (transported_point_apply p d e (q x)).trans (he x)

private theorem through_product_quotient {U V T D E : Type u}
    (q : U × V → T) (q₁ : U → D) (q₂ : V → E)
    (e : T → D × E) (he : ∀ z, e (q z) = (q₁ z.1, q₂ z.2))
    (a : U × V → U × V) (a₁ : U → U) (a₂ : V → V)
    (ha : ∀ z, a z = (a₁ z.1, a₂ z.2))
    (b : T → T) (b₁ : D → D) (b₂ : E → E)
    (hb : ∀ z, b (q z) = q (a z))
    (hb₁ : ∀ u, b₁ (q₁ u) = q₁ (a₁ u)) (hb₂ : ∀ v, b₂ (q₂ v) = q₂ (a₂ v))
    (z : U × V) :
    e (b (q z)) = (b₁ (e (q z)).1, b₂ (e (q z)).2) := by
  rw [hb, he, he, ha]
  exact Prod.ext (hb₁ z.1).symm (hb₂ z.2).symm

set_option allowUnsafeReducibility true in
attribute [local reducible] productSubalgebra

section AbstractProduct

variable {C E F g h : Type u} [CommRing C] [HopfAlgebra ℂ C] [CommRing E] [HopfAlgebra ℂ E]
  [CommRing F] [HopfAlgebra ℂ F]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (H : LieSubalgebra ℂ g) (L : LieSubalgebra ℂ h)
  (P₁ : GKCoordinates E g) (P₂ : GKCoordinates F h)
  (Q₁ : GKCoordinates E H) (Q₂ : GKCoordinates F L)
  (R : GKCoordinates C (g × h))
  (Q : GKCoordinates C (productSubalgebra H L))
  (hi₁ : (H.incl.toLinearMap.rTensor E).comp Q₁.adjoint.coact =
    P₁.adjoint.coact.comp H.incl.toLinearMap)
  (hi₂ : (L.incl.toLinearMap.rTensor F).comp Q₂.adjoint.coact =
    P₂.adjoint.coact.comp L.incl.toLinearMap)
  (hi : ((productSubalgebra H L).incl.toLinearMap.rTensor C).comp
    Q.adjoint.coact = R.adjoint.coact.comp
      (productSubalgebra H L).incl.toLinearMap)
  (hA : AlgebraicPointsSeparate E) (hB : AlgebraicPointsSeparate F)
  (hC : AlgebraicPointsSeparate C)

local notation "J" => productSubalgebra H L
local notation "P" => R
local notation "e" => productQuotientEquiv H.toSubmodule L.toSubmodule
local notation "D" => quotientAdjointComodule (J) (P) Q hi hC
local notation "D₁" => quotientAdjointComodule H P₁ Q₁ hi₁ hA
local notation "D₂" => quotientAdjointComodule L P₂ Q₂ hi₂ hB

private theorem quotient_of_split_action (p : C →ₐ[ℂ] ℂ) (p₁ : E →ₐ[ℂ] ℂ) (p₂ : F →ₐ[ℂ] ℂ)
    (hs : ∀ w : g × h, atPoint p R.adjoint w =
       (atPoint p₁ P₁.adjoint w.1, atPoint p₂ P₂.adjoint w.2))
    (z : (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule)) :
    atPoint p (RationalComodule.transport
      (A := C)
      (V := (g × h) ⧸ (J).toSubmodule) (W := (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule))
      (D) (e).symm) z =
      (atPoint p₁ (D₁) z.1,
        atPoint p₂ (D₂) z.2) := by
  refine transported_point_ext (A := C)
    (V := (g × h) ⧸ (J).toSubmodule) (W := (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule))
    p (D) (e) (J).toSubmodule.mkQ (J).toSubmodule.mkQ_surjective
    (fun w ↦ (atPoint p₁ (D₁) w.1,
      atPoint p₂ (D₂) w.2)) z ?_
  exact through_product_quotient (J).toSubmodule.mkQ H.toSubmodule.mkQ L.toSubmodule.mkQ
    (e) (productQuotientEquiv_mkQ H.toSubmodule L.toSubmodule)
    (atPoint p (P).adjoint)
    (atPoint p₁ P₁.adjoint)
    (atPoint p₂ P₂.adjoint)
    hs
    (atPoint p (D))
    (atPoint p₁ (D₁))
    (atPoint p₂ (D₂))
    (atPoint_quotientAdjoint (J) (P) Q hi hC p)
    (atPoint_quotientAdjoint H P₁ Q₁ hi₁ hA p₁)
    (atPoint_quotientAdjoint L P₂ Q₂ hi₂ hB p₂)

end AbstractProduct

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (H : LieSubalgebra ℂ g) (L : LieSubalgebra ℂ h)
  (P₁ : GKCoordinates (ℂ ⊗[ℝ] A) g) (P₂ : GKCoordinates (ℂ ⊗[ℝ] B) h)
  (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A) H) (Q₂ : GKCoordinates (ℂ ⊗[ℝ] B) L)
  (Q : GKCoordinates (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productSubalgebra H L))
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

local instance (priority := high) quotientPointBialgebra (D₀ : Type u)
    [CommRing D₀] [HopfAlgebra ℝ D₀] : Bialgebra ℂ (ℂ ⊗[ℝ] D₀) :=
  (inferInstance : HopfAlgebra ℂ (ℂ ⊗[ℝ] D₀)).toBialgebra

set_option maxHeartbeats 700000 in
/-- The quotient identification preserves the product compact action
required by the exterior decomposition of relative cochains. -/
theorem productQuotientAdjoint_atPoint (p : Points) (z : (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule)) :
    atPoint p.ofConv (RationalComodule.transport
      (A := ℂ ⊗[ℝ] (A ⊗[ℝ] B))
      (V := (g × h) ⧸ (J).toSubmodule) (W := (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule))
      (D) (e).symm) z =
      (atPoint (productPointEquiv A B p).1.ofConv (D₁) z.1,
        atPoint (productPointEquiv A B p).2.ofConv (D₂) z.2) := by
  exact quotient_of_split_action H L P₁ P₂ Q₁ Q₂ (P) Q hi₁ hi₂ hi hA hB hC
    p.ofConv (productPointEquiv A B p).1.ofConv (productPointEquiv A B p).2.ofConv
    (product_adjoint_atPoint P₁ P₂ p.ofConv) z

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
