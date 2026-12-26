import ClassicalFPP.SectionFiveQuaternionicWeightOccurrence
import ClassicalFPP.SectionFiveQuaternionicRationalTensor

/-! Dominant signed shifts of original quaternionic compact types. -/

noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open ClassicalFPP ClassicalFPP.RationalComodule TauCeti.Comodule
open LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct
attribute [local instance] LieRing.ofAssociativeRing

namespace ClassicalFPP.SectionFive

/-- Every dominant nonnegative signed shift of a compact highest weight
occurs as a highest weight in its tensor product with the original defining
representation. -/
theorem originalCompactType_signed_tensor_highest
    {p : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (α : Weight (p + 1)) (hα : Antitone α)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun j ↦ (α j : ℂ))))
    (s : Fin (p + 1) ⊕ Fin (p + 1))
    (hs : Antitone (minusculeShift α s) ∧
      ∀ j, 0 ≤ minusculeShift α s j) :
    ∃ t : (Fin τ.dim → ℂ) ⊗[ℂ] (Fin (p + 1 + (p + 1)) → ℂ),
      OriginalCompactTensorHighest p τ
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) + minusculeSignedWeight s) t := by
  obtain ⟨v, hv⟩ := hτ
  letI := τ.action
  let d := (lieAction (Fin τ.dim → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := LieModule.compLieHom _ d
  letI : LieModule.IsIrreducible ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin τ.dim → ℂ) := originalCompactType_symplecticIrreducible (p + 1) τ
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1) ⊕ Fin (p + 1) → ℂ) :=
        LieRingModule.compLieHom _ minusculeDefiningLieHom
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1) ⊕ Fin (p + 1) → ℂ) :=
        LieModule.compLieHom _ minusculeDefiningLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1 + (p + 1)) → ℂ) :=
        LieRingModule.compLieHom _ (originalDefiningSymplecticLieHom (p + 1))
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin (p + 1 + (p + 1)) → ℂ) :=
        LieModule.compLieHom _ (originalDefiningSymplecticLieHom (p + 1))
  obtain ⟨t, ht⟩ := exists_minuscule_tensor_highest α hα v hv s hs
  let e := (originalDefiningBlockLieEquiv (p + 1)).symm
  refine ⟨TensorProduct.LieModule.map (LieModuleHom.id :
    (Fin τ.dim → ℂ) →ₗ⁅ℂ, LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ⁆
      (Fin τ.dim → ℂ)) e.toLieModuleHom t, ?_⟩
  exact tensor_highestWeight_of_second_lieEquiv _ _ _ e t ht

/-- Every dominant nonnegative signed shift occurs as a rational compact
type with the prescribed highest weight. -/
theorem originalCompactType_signed_weightedType_occurs
    {p : ℕ} (τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)))
    (α : Weight (p + 1)) (hα : Antitone α)
    (hτ : OriginalCompactTypeHighest p τ
      (minusculeRowWeight (fun j ↦ (α j : ℂ))))
    (s : Fin (p + 1) ⊕ Fin (p + 1))
    (hs : Antitone (minusculeShift α s) ∧
      ∀ j, 0 ≤ minusculeShift α s j) :
    letI := τ.action
    letI := quaternionicCompactDefiningRepresentation (p + 1)
    let c := TauCeti.Comodule.tensor ℂ
      (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin τ.dim → ℂ) (Fin (p + 1 + (p + 1)) → ℂ)
    ∃ σ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      σ.Occurs c ∧ OriginalCompactTypeHighest p σ
        (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
          minusculeSignedWeight s) := by
  letI := τ.action
  letI := quaternionicCompactDefiningRepresentation (p + 1)
  obtain ⟨t, ht⟩ := originalCompactType_signed_tensor_highest τ α hα hτ s hs
  exact originalCompactTensorHighest_weightedType_occurs p τ
    (minusculeRowWeight (fun j ↦ (α j : ℂ)) +
      minusculeSignedWeight s) t ht

end ClassicalFPP.SectionFive
