import ClassicalFPP.SectionFourContentLeviProductLie
import ClassicalFPP.SectionFourOriginalGradedCompact
import ClassicalFPP.CanonicalProductPair
import ClassicalFPP.ProductPointEquivalence
import ClassicalFPP.ParabolicCoordinateConjugation

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A" => compactLeviCoordinateAlgebra p (c₁)
local notation "B" => compactLeviCoordinateAlgebra q (c₂)
local notation "L" => compactLeviCoordinateAlgebra n c
local notation "T" => A ⊗[ℝ] B
local notation "U" => ℂ ⊗[ℝ] T
local notation "V" => ℂ ⊗[ℝ] L

variable (hsep : ∀ (i : Fin p) (j : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr j)))

include hsep

/-- The complexification of the product identification on the original
real coordinate algebras. -/
def compactLeviProductComplexHopfEquiv : V ≃ₐc[ℂ] U :=
  BialgEquiv.ofBialgHom
    (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ) (compactLeviProductHopfEquiv c e hsep).toBialgHom)
    (Bialgebra.TensorProduct.map (BialgHom.id ℂ ℂ)
      (compactLeviProductHopfEquiv c e hsep).symm.toBialgHom)
    (by
      apply BialgHom.coe_linearMap_injective
      apply TensorProduct.AlgebraTensorModule.ext
      intro x y
      change x ⊗ₜ[ℝ] (compactLeviProductHopfEquiv c e hsep)
        ((compactLeviProductHopfEquiv c e hsep).symm y) = x ⊗ₜ[ℝ] y
      rw [BialgEquiv.apply_symm_apply])
    (by
      apply BialgHom.coe_linearMap_injective
      apply TensorProduct.AlgebraTensorModule.ext
      intro x y
      change x ⊗ₜ[ℝ] (compactLeviProductHopfEquiv c e hsep).symm
        ((compactLeviProductHopfEquiv c e hsep) y) = x ⊗ₜ[ℝ] y
      rw [BialgEquiv.symm_apply_apply])

local notation "Φ" => compactLeviProductComplexHopfEquiv c e hsep

theorem compactLeviProductComplexHopfEquiv_tmul (z : ℂ) (x : L) :
    Φ (z ⊗ₜ[ℝ] x) = z ⊗ₜ[ℝ] (compactLeviProductHopfEquiv c e hsep x) := rfl

/-- The product equivalence intertwines the original real conjugation
on coordinate algebras. -/
theorem compactLeviProductComplexHopfEquiv_conjugation (v : V) :
    Φ ((CoordinateConjugation.complexification L).equiv v) =
      (CoordinateConjugation.complexification T).equiv (Φ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z x =>
    rw [CoordinateConjugation.complexification_tmul,
      compactLeviProductComplexHopfEquiv_tmul c e hsep,
      compactLeviProductComplexHopfEquiv_tmul c e hsep, CoordinateConjugation.complexification_tmul]

/-- The two compact defining matrices give exactly the original
complexified defining matrix on the two sets of symplectic axes. -/
theorem compactLeviProductComplexHopfEquiv_matrix :
    compactLeviProductMatrixReindex e U ((compactLeviComplexDefiningMatrix n c).map Φ) =
      Matrix.fromBlocks
        ((compactLeviComplexDefiningMatrix p (c₁)).map (productCoordinateInl A B)) 0 0
        ((compactLeviComplexDefiningMatrix q (c₂)).map (productCoordinateInr A B)) := by
  have h := congrArg (fun M : Matrix ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q))
    ((Fin p ⊕ Fin p) ⊕ (Fin q ⊕ Fin q)) T ↦
    Matrix.map M (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] U))
    (compactLeviProductHopfEquiv_matrix c e hsep)
  rw [Matrix.fromBlocks_map] at h
  have hmap : (0 : Matrix (Fin p ⊕ Fin p) (Fin q ⊕ Fin q) T).map
      (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] U) = 0 := Matrix.map_zero _ (map_zero _)
  have hmap' : (0 : Matrix (Fin q ⊕ Fin q) (Fin p ⊕ Fin p) T).map
      (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] U) = 0 := Matrix.map_zero _ (map_zero _)
  rw [hmap, hmap'] at h
  have hl (x : A) : productCoordinateInl A B ((1 : ℂ) ⊗ₜ[ℝ] x) =
      (1 : ℂ) ⊗ₜ[ℝ] (x ⊗ₜ[ℝ] (1 : B)) := by
    simp [productCoordinateInl, Bialgebra.unitBialgHom]
  have hr (y : B) : productCoordinateInr A B ((1 : ℂ) ⊗ₜ[ℝ] y) =
      (1 : ℂ) ⊗ₜ[ℝ] ((1 : A) ⊗ₜ[ℝ] y) := by
    simp [productCoordinateInr, Bialgebra.unitBialgHom]
  have hfull : (compactLeviComplexDefiningMatrix n c).map Φ =
      ((compactLeviGenericMatrix n c).map (compactLeviProductHopfEquiv c e hsep)).map
        (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] U) := by
    ext i j
    exact compactLeviProductComplexHopfEquiv_tmul c e hsep 1 _
  have hleft : (compactLeviComplexDefiningMatrix p (c₁)).map (productCoordinateInl A B) =
      ((compactLeviGenericMatrix p (c₁)).map (Algebra.TensorProduct.includeLeft : A →ₐ[ℝ] T)).map
        (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] U) := by
    ext i j
    exact hl _
  have hright : (compactLeviComplexDefiningMatrix q (c₂)).map (productCoordinateInr A B) =
      ((compactLeviGenericMatrix q (c₂)).map (Algebra.TensorProduct.includeRight : B →ₐ[ℝ] T)).map
        (Algebra.TensorProduct.includeRight : T →ₐ[ℝ] U) := by
    ext i j
    exact hr _
  rw [hfull, hleft, hright]
  exact h

end ClassicalFPP.SectionFour
