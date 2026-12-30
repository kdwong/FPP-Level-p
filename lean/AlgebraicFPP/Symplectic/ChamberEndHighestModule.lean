import ClassicalFPP.LieIrreduciblePullbackEquiv
import ClassicalFPP.SectionFiveHighestSubmodule
import AlgebraicFPP.Symplectic.ChamberJointHighest
import ClassicalFPP.SectionFiveMinusculeDefiningCyclic
import ClassicalFPP.SectionFiveQuaternionicChamberLemmas

/-! Restriction of an irreducible end module to its commuting symplectic factors. -/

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

variable {m : ℕ} {L₀ : Type} [LieRing L₀] [LieAlgebra ℂ L₀]
  (φ : (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) ≃ₗ⁅ℂ⁆ L₀)
  (T : Type) [AddCommGroup T] [Module ℂ T] [LieRingModule L₀ T] [LieModule ℂ L₀ T]

theorem hEndDetectedProductIrreducibility
    (hi : LieModule.IsIrreducible ℂ L₀ T) :
    let r := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    letI : LieRingModule
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) T :=
      LieRingModule.compLieHom T r
    letI : LieModule ℂ
        (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) T :=
      LieModule.compLieHom T r
    LieModule.IsIrreducible ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) T := by
  letI : LieModule.IsIrreducible ℂ L₀ T := hi
  letI : Nontrivial T := LieModule.nontrivial_of_isIrreducible ℂ L₀ T
  exact lieIrreducible_pullback_equiv φ

theorem hEndModelActionsCommute :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    let Q := R.comp (LieHom.inr ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
    ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ)
      (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ), Commute (P X) (Q Y) := by
  intro R P Q X Y
  apply sub_eq_zero.mp
  have hz : ⁅((endPositiveStandardEquiv m) X, (0 : LieAlgebra.Symplectic.sp (Fin 1) ℂ)),
      ((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), Y)⁆ =
      (0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ) :=
    Prod.ext (lie_zero ((endPositiveStandardEquiv m) X)) (zero_lie Y)
  have h := R.map_lie ((endPositiveStandardEquiv m) X, 0) (0, Y)
  exact h.symm.trans ((congrArg R hz).trans R.map_zero)

variable [Module.Finite ℂ T]

theorem hEndZeroPositiveHighestFixed :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    ∀ u : T, u ≠ 0 →
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u = 0) →
      (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
      ∀ X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ, P X u = 0 := by
  intro R P
  exact hZeroHighestFixed P

theorem hEndPositiveTrivialFromFixedVector
    (hi : LieModule.IsIrreducible ℂ L₀ T) :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    let Q := R.comp (LieHom.inr ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
    ∀ u : T, u ≠ 0 →
      (∀ X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ, P X u = 0) →
      ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (v : T), P X v = 0 := by
  intro R P Q u hu hfixed
  let L := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ
  letI : LieRingModule L T := LieRingModule.compLieHom T R
  letI : LieModule ℂ L T := LieModule.compLieHom T R
  letI : LieModule.IsIrreducible ℂ L T := hEndDetectedProductIrreducibility φ T hi
  have hleft (X : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ) :
      R (X, 0) u = 0 := by
    obtain ⟨Y, rfl⟩ := (endPositiveStandardEquiv m).surjective X
    exact hfixed Y
  intro X v
  exact hLeftFactorFixed (A := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
    (B := LieAlgebra.Symplectic.sp (Fin 1) ℂ) u hu hleft ((endPositiveStandardEquiv m) X) v
set_option synthInstance.maxHeartbeats 100000 in
theorem hEndZeroPositiveRowTrivial
    (hi : LieModule.IsIrreducible ℂ L₀ T) :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    ∀ (ξ : Weight (m + 1)) (u : T), u ≠ 0 → ξ = 0 →
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) →
      (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
      ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) (v : T), P X v = 0 := by
  intro R P ξ u hu hξ hcartan hnil
  have hzero (H : minusculeCartan (I := Fin (m + 1))) : P H.val u = 0 := by
    have hw : minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H = 0 := by
      simp [hξ, minusculeRowWeight]
    exact (hcartan H).trans ((congrArg (fun c : ℂ ↦ c • u) hw).trans (zero_smul ℂ u))
  have hfixed := hEndZeroPositiveHighestFixed φ T u hu hzero hnil
  exact hEndPositiveTrivialFromFixedVector φ T hi u hu hfixed

theorem hEndPositiveHighestEmbedding :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    ∀ u : T, u ≠ 0 →
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
        minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) →
      (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
      ∃ j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T,
        Function.Injective j ∧ j (Pi.single (.inl 0) 1) = u ∧
        ∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
          j (X.val.mulVec v) = P X (j v) := by
  intro R P u hu hcartan hnil
  let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
  let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
  letI : LieRingModule g T := LieRingModule.compLieHom T P
  letI : LieModule ℂ g T := LieModule.compLieHom T P
  letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
  letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
  let v : U := Pi.single (.inl 0) 1
  let S := LieSubmodule.lieSpan ℂ g {v}
  let N := LieSubmodule.lieSpan ℂ g {u}
  let vS : S := ⟨v, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  let uN : N := ⟨u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  have hv : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (minusculePositiveAlgebra m) (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) v :=
    minusculeDefining_first_highest m
  have hu' : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (minusculePositiveAlgebra m) (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) u := by
    refine ⟨hu, (LieModule.mem_weightSpace _ _).mpr hcartan, ?_⟩
    intro X hX
    exact hnil ⟨X, hX⟩
  letI : LieModule.IsIrreducible ℂ g S := isIrreducible_lieSpan_symplectic_highest _ v hv
  letI : LieModule.IsIrreducible ℂ g N := isIrreducible_lieSpan_symplectic_highest _ u hu'
  have hvS := highestWeightVector_of_injective_lieHom _ _ _ S.incl
    (fun _ _ he ↦ Subtype.ext he) vS hv
  have huN := highestWeightVector_of_injective_lieHom _ _ _ N.incl
    (fun _ _ he ↦ Subtype.ext he) uN hu'
  obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra m
  have hvRoot : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (m + 1))) H)
      (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) vS := hpositive ▸ hvS
  have huRoot : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (m + 1))) H)
      (minusculeSignedWeight (.inl (0 : Fin (m + 1)))) uN := hpositive ▸ huN
  obtain ⟨e, he⟩ := exists_lieModuleEquiv_of_same_root_highestWeight
    (minusculeCartan (I := Fin (m + 1))) H hregular _ vS uN hvRoot huRoot
  have hStop : S = ⊤ := minusculeDefining_lieSpan_basis_eq_top (0 : Fin (m + 1))
  let J : U →ₗ⁅ℂ,g⁆ T :=
    (N.incl.comp e.toLieModuleHom).comp
      { toLinearMap :=
          { toFun := fun z ↦ ⟨z, by rw [hStop]; trivial⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_lie' := fun {_ _} ↦ rfl }
  refine ⟨J.toLinearMap, ?_, ?_, fun X z ↦ J.map_lie X z⟩
  · intro x y hxy
    have heq := e.injective (Subtype.ext hxy)
    exact congrArg Subtype.val heq
  · exact congrArg Subtype.val he

theorem hEndPositiveEmbeddingNegative :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    let Q := R.comp (LieHom.inr ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
    ∀ (j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T),
      (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
        j (X.val.mulVec v) = P X (j v)) →
      ∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (c : ℂ),
        Q Y (j (Pi.single (.inl 0) 1)) = c • j (Pi.single (.inl 0) 1) →
        ∀ v, Q Y (j v) = c • j v := by
  intro R P Q
  exact hScalarOnDefining P Q (hEndModelActionsCommute φ T)

end ClassicalFPP.SectionFive.Chamber
