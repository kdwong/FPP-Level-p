import ClassicalFPP.SectionFourContentLeviProductModule
import ClassicalFPP.SectionFourContentLeviProductForm
import ClassicalFPP.SectionFourProductRealConjugation
import ClassicalFPP.SectionFourPairConjugationTransport
import ClassicalFPP.SectionFourSemilinearProduct

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups WithConv
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

private local instance productFormRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance productFormComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {n p q : ℕ} (c : Fin n → ℝ) (e : Fin n ≃ Fin p ⊕ Fin q)
local notation "c₁" => c ∘ e.symm ∘ Sum.inl
local notation "c₂" => c ∘ e.symm ∘ Sum.inr
local notation "A" => compactLeviCoordinateAlgebra p (c₁)
local notation "B" => compactLeviCoordinateAlgebra q (c₂)
local notation "U" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "P" => originalGradedLeviPair n c
local notation "Pprod" => productPairCoordinates (originalGradedLeviPair p (c₁))
  (originalGradedLeviPair q (c₂))
local notation "Γ" => originalGradedLeviPairConjugation n c
local notation "Γ₁" => originalGradedLeviPairConjugation p (c₁)
local notation "Γ₂" => originalGradedLeviPairConjugation q (c₂)
local notation "γ" => CoordinateConjugation.complexification (A ⊗[ℝ] B)
local notation "j" => contentLeviProductLieJoin c e
local notation "κ" => semilinearProdCongr (originalRotationLeviConjugation p (c₁))
  (originalRotationLeviConjugation q (c₂))

variable (hsep : ∀ (i : Fin p) (k : Fin q), c (e.symm (.inl i)) ≠ c (e.symm (.inr k)))
  (habs : ∀ (i : Fin p) (k : Fin q), |c (e.symm (.inl i))| ≠ |c (e.symm (.inr k))|)
local notation "Φ" => compactLeviProductComplexHopfEquiv c e hsep


local notation "Coord" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra n c
local notation "Gfull" => originalGradedLevi n c
local notation "Gprod" => originalGradedLevi p (c₁) × originalGradedLevi q (c₂)

private theorem productForm_inclusion (D : AlgebraicGroupLieAlgebra ℂ U) :
    (j) ((Pprod).inclusion D) = (P).inclusion
      (@coordinateTangentMap Coord U _ _ _ _ (Φ).toBialgHom D) :=
  originalGradedLevi_product_inclusion c e hsep D

private theorem productForm_adjoint (f : U →ₐ[ℂ] ℂ) (Z : Gprod) :
    (j) (@atPoint U Gprod _ _ _ _ f (Pprod).adjoint Z) =
      @atPoint Coord Gfull _ _ _ _ (f.comp (Φ).toAlgEquiv.toAlgHom) (P).adjoint ((j) Z) :=
  originalGradedLevi_product_adjoint_atPoint c e hsep (toConv f) Z

include hsep in
private theorem productForm_points : AlgebraicPointsSeparate U :=
  @algebraicPointsSeparate_algEquiv Coord U _ _ _ _ (Φ).toAlgEquiv
    (compactLeviComplexAlgebraicPointsSeparate n c)

private theorem productForm_lie (z : Gprod) : (j) ((κ) z) = (Γ).lie ((j) z) :=
  (show (j) ((κ) z) = originalRotationLeviConjugation n c ((j) z) from
    (contentLeviProductLieJoin_conjugation c e z).symm).trans
    (congrArg (fun f ↦ f ((j) z)) (originalGradedLeviPairConjugation_lie n c)).symm

private theorem productForm_coordinate (x : Coord) :
    (Φ) ((Γ).coordinate.equiv x) = (γ).equiv ((Φ) x) :=
  (congrArg (fun δ : CoordinateConjugation Coord ↦ (Φ) (δ.equiv x))
    (originalGradedLeviPairConjugation_coordinate n c)).trans
      (compactLeviProductComplexHopfEquiv_conjugation c e hsep x)

include hsep habs
set_option maxHeartbeats 800000 in
/-- The real form on the actual product pair has componentwise original
rotation conjugation and the real product coordinate algebra. -/
def originalGradedLeviProductConjugation : PairConjugation (Pprod) :=
  pairCoordinateConjugation (P) (Pprod)
    (Φ).toBialgHom (j) (contentLeviProductLieEquiv c e habs).injective (Γ) γ κ
    (fun z ↦ productForm_lie c e z)
    (fun x ↦ productForm_coordinate c e hsep x)
    (fun D ↦ originalGradedLevi_product_inclusion c e hsep D)
    (fun f z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (toConv f) z)

theorem originalGradedLeviProductConjugation_compatible :
    ProductConjugationCompatibility (Γ₁) (Γ₂)
      (originalGradedLeviProductConjugation c e hsep habs) where
  point k l := productPoint_real_conjugation A B k l
  lie _ _ := rfl

set_option maxHeartbeats 800000 in
/-- The actual product identification retains every value of the
original invariant Hermitian form. -/
theorem exists_originalGradedLeviProductForm
    (X : Representations.{0} (P)) (H : X.InvariantHermitianForm (Γ)) :
    ∃ K : (originalGradedLeviProductModule c e hsep X).InvariantHermitianForm
        (originalGradedLeviProductConjugation c e hsep habs), K.toForm = H.toForm := by
  simpa only [originalGradedLeviProductModule, originalGradedLeviProductConjugation] using
    (exists_pairCoordinateTransport_form (P) (Pprod)
      (Φ).toBialgHom (j) (contentLeviProductLieEquiv c e habs).injective (Γ) γ κ
      (fun z ↦ productForm_lie c e z)
      (fun x ↦ productForm_coordinate c e hsep x)
      (fun D ↦ originalGradedLevi_product_inclusion c e hsep D)
      (fun f z ↦ originalGradedLevi_product_adjoint_atPoint c e hsep (toConv f) z)
      (productForm_points c e hsep) X H)

end ClassicalFPP.SectionFour
