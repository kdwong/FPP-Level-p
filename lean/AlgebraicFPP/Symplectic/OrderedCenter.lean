import AlgebraicFPP.Symplectic.BlockOrderedBasis
import ClassicalFPP.SectionFourMatrixCharacterReindex
import ClassicalFPP.UnitaryBlockCharacters

/-! Changing the split basis leaves the full central character
in the original matrix coordinates unchanged. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1080000
set_option maxRecDepth 3300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates

open SectionFour Matrix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  {F : UnitarySignatureContext P p q} {C : UnitaryMatrixCoordinates F}
  {d : UnitaryBlockDatum p q} {B D : Type}
  [CommRing B] [HopfAlgebra ℂ B] [CommRing D] [HopfAlgebra ℂ D]
  (Q : C.BlockInductionCoordinates d B D)

variable (r : d.LowerOrder)
local notation "M" => UnitaryMatrixLie p q
local notation "I" => Fin (p + q)
local notation "Zₘ" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (M))


theorem ordered_center (χ : Zₘ →ₐ[ℂ] ℂ) (X : Representations.{0} P)
    (h : HasInfinitesimalCharacter X.action (χ.comp (envelopingCenterMapOfLieEquiv
      (Q.orderedLie r)))) :
    HasInfinitesimalCharacter (C.matrixAction X) χ := by
  let e := Q.orderedLie r
  let E := TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e
  have h₀ : HasInfinitesimalCharacter (X.action.comp e.symm.toLieHom) χ := by
    have h₁ := h.comp_lieEquiv e.symm
    have he : (χ.comp (envelopingCenterMapOfLieEquiv e)).comp
        (envelopingCenterMapOfLieEquiv e.symm) = χ := by
      apply AlgHom.ext
      intro z
      refine congrArg χ ?_
      apply Subtype.ext
      change E (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ e.symm z.val) = z.val
      rw [← TauCeti.UniversalEnvelopingAlgebra.mapEquiv_symm]
      exact E.apply_symm_apply _
    rwa [he] at h₁
  let σ := (r.slot.trans Q.order.symm).symm
  let S := conjugateBasis Q.splitBasis
  have h₁ := matrix_hasInfinitesimalCharacter_reindex _ _ h₀ σ
  have h₂ := h₁.comp_lieEquiv S
  have hS : χ.comp (envelopingCenterMapOfLieEquiv S) = χ := by
    apply AlgHom.ext
    intro z
    refine congrArg χ ?_
    apply Subtype.ext
    refine matrixInner_envelopingCenter_fixed (p + q) Q.splitBasis⁻¹ S.toLieHom ?_ z
    intro x
    change ((Q.splitBasis : M)⁻¹ * x * (Q.splitBasis : M)) =
      ((Q.splitBasis⁻¹).val * x * ((Q.splitBasis⁻¹)⁻¹).val)
    rw [inv_inv]
    exact congrArg (fun y : M ↦ y * x * (Q.splitBasis : M))
      (Matrix.GeneralLinearGroup.coe_inv Q.splitBasis).symm
  rw [hS] at h₂
  have ha : ((X.action.comp e.symm.toLieHom).comp (Matrix.reindexLieEquiv σ).toLieHom).comp
      S.toLieHom = C.matrixAction X := by
    apply LieHom.ext
    intro x
    change X.action (e.symm (Matrix.reindexLieEquiv σ (S x))) = X.action (C.lie.symm x)
    apply congrArg X.action
    apply e.injective
    change e (e.symm (Matrix.reindexLieEquiv σ (S x))) = e (C.lie.symm x)
    rw [e.apply_symm_apply]
    change Matrix.reindexLieEquiv σ (S x) =
      Matrix.reindexLieEquiv σ (S (C.lie (C.lie.symm x)))
    rw [C.lie.apply_symm_apply]
  rwa [ha] at h₂

end ClassicalFPP.UnitaryMatrixCoordinates.BlockInductionCoordinates
