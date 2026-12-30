import AlgebraicFPP.HCRealPointHermitianPairForm
import AlgebraicFPP.Symplectic.Form
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCFirstLevel
import ClassicalFPP.SectionFourSelectedLines
import ClassicalFPP.RationalTensorOccurrenceTransport
import Batteries.Tactic.OpenPrivate

/-! The first noncompact level under the symplectic reflection. -/

noncomputable section
open Langlands.HarishChandra

open LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing
private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

open RationalComodule TauCeti.Comodule
open private centralDualMatrix_transpose from ClassicalFPP.SectionFourCentralDualPair

variable {r : ℕ}
local notation "A" => compactSymplecticCoordinateAlgebra r
local notation "P" => originalSymplecticCartanPair r
local notation "D" => originalNativeCompactWeightData r
local notation "J" => centralDualLie r
local notation "Φ" => centralDualCompactCoordinate r
local notation "sep" => compactCoordinateAlgebraicPointsSeparate r
local notation "Γ" => originalSymplecticPairConjugation r
local notation "ρ" => (P).noncompactAdjointComodule sep

private theorem dual_noncompact (u : (P).p) : J u.val ∈ (P).p := by
  let θ := complexificationLieEquiv (P).theta
  have he : θ (J u.val) = J (θ u.val) := by
    apply symplecticComplexification.injective
    apply Subtype.ext
    have ht (z) := symplecticComplexification_theta (I := Fin r) (P).theta (fun _ ↦ rfl) z
    change (symplecticComplexification (θ (J u.val))).val =
      (symplecticComplexification (J (θ u.val))).val
    rw [ht, centralDualLie_matrix, centralDualLie_matrix, ht, centralDualMatrix_transpose]
    simp only [centralDualMatrix, Matrix.mul_neg, Matrix.neg_mul]
  rw [show θ u.val = -u.val from (P).complexificationTheta_neg u.property, map_neg] at he
  apply ((P).mem_noncompact_iff_killingForm_compact_zero _).mpr
  intro y
  have h := killingForm_of_equiv_apply θ (J u.val) y.val
  rw [he, show θ y.val = y.val from (P).complexificationTheta_fixed y.property, map_neg,
    LinearMap.neg_apply] at h
  exact neg_eq_self.mp h

private theorem dual_neighbor {τ σ : CompactType A} (h : (D).IsNeighbor τ σ) :
    (D).IsNeighbor (centralDualCompactType τ) (centralDualCompactType σ) := by
  let f : (P).p →ₗ[ℂ] (P).p := ((J).toLinearEquiv.toLinearMap.comp (P).p.subtype).codRestrict
    (P).p dual_noncompact
  have hf : Function.Involutive f := fun u ↦ Subtype.ext (centralDualLie_involutive r u.val)
  let ρ' := corestrictRationalComodule (Φ).toCoalgHom ρ
  have hcol : f.rTensor (ℂ ⊗[ℝ] A) ∘ₗ (ρ).coact = ρ'.coact ∘ₗ f := by
    apply colinear_of_algebraicPoints sep
    intro k u
    rw [show atPoint k ρ' (f u) = _ from pairCoordinate_corestrict_atPoint
      (Φ).toBialgHom ρ k (f u)]
    apply Subtype.ext
    have ha (p) (z : (P).p) : (atPoint p ρ z).val = atPoint p (P).adjoint z.val :=
      (atPoint_natural p (P).p.subtype ((P).noncompactAdjointComodule_inclusion sep) z).symm
    change J (atPoint k ρ u).val = (atPoint _ ρ (f u)).val
    rw [ha, ha]
    exact centralDualPair_adjoint r k u.val
  exact (compactType_occurs_tensor_bijective_right_iff (centralDualCompactType τ).action ρ ρ'
    (@TauCeti.Comodule.Hom.mk ℂ _ _ _ _ _ _ _ _ _ ρ _ _ ρ' f hcol) hf.bijective (centralDualCompactType σ)).mpr
      ((compactType_occurs_tensor_corestrict_iff (Φ).toBialgHom (Φ).injective σ τ.action ρ).mpr h)

variable (X : HC.{0} (splitSymplecticPresentation r).pair)

theorem centralDual_invariant_form (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation r) X) (hH : H.Nondegenerate) :
    ∃ F : ABPTV.InvariantHermitianForm (splitSymplecticPresentation r) (centralDualObject r X), F.Nondegenerate ∧ F.toForm = H.toForm := by
  let b := H.toPairForm X (originalSymplecticCartanPair_real r) (compactOriginalRealPoints_separating r)
  have h : ∃ G : (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r X)).InvariantHermitianForm Γ, G.toForm = H.toForm :=
    exists_pairCoordinateTransport_form (P).pairCoordinates (P).pairCoordinates
    (Φ).toBialgHom (J).toLieHom (J).injective Γ (Γ).coordinate (Γ).lie
    (centralDualLie_conjugation r) (centralDualCompactCoordinate_conjugation r)
    (centralDualPair_inclusion r) (centralDualPair_adjoint r) sep (ABPTV.inCoordinates (splitSymplecticPresentation r) X) b
  obtain ⟨G, he⟩ := h
  refine ⟨ABPTV.InvariantHermitianForm.ofPairForm (centralDualObject r X)
    (originalSymplecticCartanPair_real r) G, ?_, he⟩
  change G.toForm.Nondegenerate
  rw [he]
  exact hH

/-- Every lowest type and every noncompact neighbour in the reflected
representation contributes the same isotypic subspace before reflection. -/
theorem centralDual_firstLevel_le :
    ABPTV.firstLevel (splitSymplecticPresentation r) D (centralDualObject r X) ≤ ABPTV.firstLevel (splitSymplecticPresentation r) D X := by
  have hφ : (Φ).symm = Φ := DFunLike.ext _ _ fun a ↦
    (congrArg (fun y ↦ (Φ).symm y) (centralDualCompactCoordinate_involutive r a).symm).trans
      ((Φ).symm_apply_apply (Φ a))
  have hc : corestrictRationalComodule (U := X.obj.V) (Φ).toCoalgHom (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r X)).coaction =
      (ABPTV.inCoordinates (splitSymplecticPresentation r) X).coaction := by
    rw [centralDualObject_coaction]
    simpa only [hφ] using! corestrictRationalComodule_equiv_cancel (V := X.obj.V) Φ (ABPTV.inCoordinates (splitSymplecticPresentation r) X).coaction
  rw [ABPTV.InvariantHermitianForm.firstLevel_sum (X := centralDualObject r X)]
  apply iSup_le
  intro σ
  apply iSup_le
  rintro ⟨τ, hτ, hσ⟩
  have ht := centralDualCompact_lowest r (U := X.obj.V) (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r X)).coaction τ hτ
  rw [hc] at ht
  have his := compactType_isotypic_corestrict_eq (U := X.obj.V) (Φ).toCoalgHom (Φ).injective σ
    (ABPTV.inCoordinates (splitSymplecticPresentation r) (centralDualObject r X)).coaction
  rw [hc] at his
  refine his.symm.le.trans ?_
  exact ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation r) X D ht
    (hσ.imp (congrArg centralDualCompactType) dual_neighbor)

end ClassicalFPP.SectionFour
