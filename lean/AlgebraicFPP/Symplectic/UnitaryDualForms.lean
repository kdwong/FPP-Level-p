import AlgebraicFPP.Symplectic.ConjugateHighest
import AlgebraicFPP.Symplectic.ConjugateIsotypic
import AlgebraicFPP.Symplectic.ConjugateForm
import ClassicalFPP.SectionFiveUnitaryIntervals
import ClassicalFPP.SectionFourReversalTransport
import ClassicalFPP.SectionThreeLeviProductTransfer
import ClassicalFPP.UnitaryBlockCharacters

/-! The contragredient sign comparison follows from the conjugate-module rule
on the Hermitian part of the unitary classification. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open ClassicalFPP.SectionThree ClassicalFPP.SectionFour ClassicalFPP.UnitaryBlockDatum
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.UnitarySignatureContext

open private ClassicalFPP.SectionFour.pairIsoLinearEquiv from ClassicalFPP.SectionFourReversalTransport

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {p q : ℕ}
  (F : UnitarySignatureContext P p q) (sep : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))

/-- On Hermitian parameters, reversing and negating both rows gives the
conjugate module. This hypothesis does not prescribe an invariant form
on that module. -/
def ConjugateParameters : Prop :=
  ∀ d : UnitaryBlockDatum p q, d.IsValid →
    (∃ H : (F.representation d).InvariantHermitianForm F.conjugation, H.toForm.Nondegenerate) →
    Nonempty (F.representation d.dual ≅
      (F.representation d).conjugateModule F.conjugation sep)

variable {F} (C : UnitaryMatrixCoordinates F) (std : C.IsStandard)
    (uniq : ∀ (τ δ : CompactType A) (μ : UnitaryWeight p q),
      C.compact.HasHighestWeight τ μ → C.compact.HasHighestWeight δ μ →
      UnitaryMatrixCoordinates.CompactTypesEquivalent τ δ)

include std uniq in
private theorem conjugate_weight_mem {d : UnitaryBlockDatum p q}
    (e : F.representation d.dual ≅ (F.representation d).conjugateModule F.conjugation sep)
    (μ : UnitaryWeight p q) (hμ : μ.IsDominantIntegral)
    (h : (contragredient μ).IsDominantIntegral) (v : (F.representation d.dual).V)
    (hv : v ∈ F.weightSpace d.dual (contragredient μ) h) :
    (ConjugateSpace.of (F.representation d).V).symm (Representations.linearMap e.hom v) ∈
      F.weightSpace d μ hμ := by
  let τ := F.compactType μ hμ
  let δ := F.compactType (contragredient μ) h
  let σ := τ.conjugated F.conjugation.coordinate sep
  let Y := (F.representation d).conjugateModule F.conjugation sep
  let S : LeviCompactType (ℂ ⊗[ℝ] A) := ⟨σ.dim, σ.action, σ.simple⟩
  let T : LeviCompactType (ℂ ⊗[ℝ] A) := ⟨δ.dim, δ.action, δ.simple⟩
  obtain ⟨f,hf⟩ := uniq σ δ _ (C.conjugate_highest sep (std.1.1 μ hμ)) (std.1.1 _ h)
  letI := S.action
  letI := T.action
  have hY : Representations.linearMap e.hom v ∈ σ.isotypic Y.coaction :=
    leviCompactType_isotypic_le_of_type_surjection S T Y ⟨f.toLinearMap,hf.symm⟩ f.surjective
      (leviType_isotypicEquiv e T ⟨v,hv⟩).property
  dsimp only [Y] at hY
  rw [Representations.conjugateModule_coaction] at hY
  exact τ.conjugate_isotypic F.conjugation.coordinate sep (F.representation d).coaction hY

include std uniq in
theorem dual_forms_of_conjugate (rule : F.ConjugateParameters sep) : F.DualIsotypicForms := by
  intro d hd H hH
  obtain ⟨e⟩ := rule d hd ⟨H,hH.1⟩
  have hlow := (std.2.2 d.dual (d.dual_valid hd)).1
  let H' := (H.onConjugate sep).pullback e.hom
  have hnd : H'.toForm.Nondegenerate :=
    invariantForm_pullback_pairIso_nondegenerate e _ (H.onConjugate_nondegenerate sep hH.1)
  refine ⟨H', ⟨hnd,hlow,?_⟩, ?_⟩
  · rw [d.dual_lowest] at hlow ⊢
    obtain ⟨h,occ,_⟩ := hlow
    obtain ⟨hμ,_,pos⟩ := hH.2.2
    refine ⟨h,occ,?_⟩
    intro v hv hv0
    have hw := conjugate_weight_mem sep C std uniq e d.lowestWeight hμ h v hv
    apply pos _ hw
    intro hz
    have hz' := (ConjugateSpace.of (F.representation d).V).symm.injective
      (hz.trans (map_zero (ConjugateSpace.of (F.representation d).V).symm).symm)
    exact hv0 ((ClassicalFPP.SectionFour.pairIsoLinearEquiv e).injective
      (hz'.trans (map_zero (ClassicalFPP.SectionFour.pairIsoLinearEquiv e)).symm))
  intro μ h v hv
  have hμ : μ.IsDominantIntegral := by
    simpa only [contragredient_involutive μ] using contragredient_dominant h
  exact ⟨hμ, _, conjugate_weight_mem sep C std uniq e μ hμ h v hv, rfl⟩

end ClassicalFPP.UnitarySignatureContext
