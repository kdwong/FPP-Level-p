import SharedGK.Modules.Basic
import ClassicalFPP.SectionFiveQuaternionicMatrixLieAction
import ClassicalFPP.SectionFiveQuaternionicFactorHighestAllRanks
import ClassicalFPP.SectionFiveQuaternionicFactorRegular
import ClassicalFPP.SectionFiveMinusculeDefiningCyclic

/-! A compact type with first fundamental highest weight is the defining module. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits LieAlgebra Representation UniversalEnvelopingAlgebra
open Langlands.RealCoveringGroups ClassicalFPP.SectionSix ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour
open scoped TensorProduct BigOperators Quaternion DirectSum Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option maxRecDepth 4000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing

variable {r : ℕ} (detectingPositive : CompactType (quaternionicCompactCoordinateAlgebra r))

theorem hDetectingPositiveDefining (i : Fin r) (hi : i.val = 0)
    (h : OriginalCompactFactorHighest r detectingPositive (minusculeSignedWeight (.inl i))) :
    ∃ E : (Fin detectingPositive.dim → ℂ) ≃ₗ[ℂ] (Fin r ⊕ Fin r → ℂ),
      ∀ (X : LieAlgebra.Symplectic.sp (Fin r) ℂ) (v : Fin detectingPositive.dim → ℂ),
        E (quaternionicCompactMatrixAction r detectingPositive.action X v) =
          X.val.mulVec (E v) := by
  rcases r with _ | p
  · exact Fin.elim0 i
  have hzero : i = (⟨0,by omega⟩ : Fin (p + 1)) := Fin.ext hi
  rw [hzero] at h
  obtain ⟨positiveHighest,hpne,hpCartan,hpNil⟩ := h
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin detectingPositive.dim → ℂ) := LieRingModule.compLieHom _
    (quaternionicCompactMatrixLieHom (p + 1) detectingPositive.action)
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ)
      (Fin detectingPositive.dim → ℂ) := LieModule.compLieHom _
    (quaternionicCompactMatrixLieHom (p + 1) detectingPositive.action)
  let g := LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ
  let U := (Fin (p + 1) ⊕ Fin (p + 1) → ℂ)
  letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
  letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
  letI : LieModule.IsIrreducible ℂ g (Fin detectingPositive.dim → ℂ) :=
    originalCompactType_symplecticIrreducible (p + 1) detectingPositive
  let t : U := Pi.single (.inl (⟨0, by omega⟩ : Fin (p + 1))) 1
  let N := LieSubmodule.lieSpan ℂ g {t}
  have ht : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p)
      (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (p + 1)))) t :=
    minusculeDefining_first_highest p
  have hNtop : N = ⊤ := minusculeDefining_lieSpan_basis_eq_top (⟨0, by omega⟩ : Fin (p + 1))
  letI : LieModule.IsIrreducible ℂ g N := isIrreducible_lieSpan_symplectic_highest _ t ht
  let tN : N := ⟨t, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have htN : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p)
      (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (p + 1)))) tN :=
    highestWeightVector_of_injective_lieHom _ _ _ N.incl
      (fun x y he ↦ Subtype.ext he) tN ht
  have hp : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (minusculePositiveAlgebra p)
      (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (p + 1)))) positiveHighest := by
    refine ⟨hpne, (LieModule.mem_weightSpace _ _).mpr hpCartan, ?_⟩
    intro X hX
    exact hpNil ⟨X, (congrArg (fun L ↦ X ∈ L)
      (chosenMinusculeStandardPositiveElement_positiveAlgebra p)).mp hX⟩
  obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra p
  have hpRoot : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (p + 1))) H)
      (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (p + 1)))) positiveHighest :=
    hpositive ▸ hp
  have htRoot : IsHighestWeightVector (minusculeCartan (I := Fin (p + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (p + 1))) H)
      (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (p + 1)))) tN :=
    hpositive ▸ htN
  obtain ⟨e, _⟩ := exists_lieModuleEquiv_of_same_root_highestWeight
    (minusculeCartan (I := Fin (p + 1))) H hregular
    (minusculeSignedWeight (.inl (⟨0, by omega⟩ : Fin (p + 1))))
    positiveHighest tN hpRoot htRoot
  let F₀ := N.incl.comp e.toLieModuleHom
  have hinj : Function.Injective F₀ := fun _ _ he ↦ e.injective (Subtype.ext he)
  have hsurj : Function.Surjective F₀ := by
    intro v
    let vN : N := ⟨v, by rw [hNtop]; trivial⟩
    refine ⟨e.symm vN, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply vN)
  let E := LinearEquiv.ofBijective F₀.toLinearMap ⟨hinj, hsurj⟩
  refine ⟨E, fun X v ↦ ?_⟩
  exact F₀.map_lie X v

end ClassicalFPP.SectionFive.Chamber
