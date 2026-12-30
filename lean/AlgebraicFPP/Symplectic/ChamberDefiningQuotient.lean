import AlgebraicFPP.Symplectic.ChamberEndHighestModule
import ClassicalFPP.SectionFiveQuaternionicTensorEquivariance
import ClassicalFPP.SectionFiveQuaternionicDefiningEvaluation

/-! A simple product module with a joint highest vector of weights
the first fundamental weight and rank-one weight $r$ is a quotient
of the tensor product of the defining module and the $r$-th symmetric power. -/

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

variable [Module.Finite ℂ T]

set_option synthInstance.maxHeartbeats 300000 in
theorem defining_symmetric_quotient (hi : LieModule.IsIrreducible ℂ L₀ T)
    (r : ℕ) (u : T) (hu : u ≠ 0) :
    let R := (LieModule.toEnd ℂ L₀ T).comp
      φ.toLieHom
    let P := R.comp ((LieHom.inl ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ)).comp (endPositiveStandardEquiv m).toLieHom)
    let Q := R.comp (LieHom.inr ℂ
      (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ)
      (LieAlgebra.Symplectic.sp (Fin 1) ℂ))
    (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
      minusculeSignedWeight (.inl (0 : Fin (m + 1))) H • u) →
    (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
    (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
      minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) →
    (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) →
    ∃ (J : ((Fin (m + 1) ⊕ Fin (m + 1) → ℂ) ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) →ₗ[ℂ] T),
      Function.Surjective J ∧
      (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) w,
        J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w)) ∧
      (∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) w,
        J (TensorProduct.map LinearMap.id
          (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
            Q Y (J w)) := by
  intro R P Q hp hpnil hn hnnil
  let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
  let h := LieAlgebra.Symplectic.sp (Fin 1) ℂ
  let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
  let H := symplecticDefiningHomSpace P
  let d := symplecticDefiningHomAction P Q (hEndModelActionsCommute φ T)
  letI : LieRingModule h H := LieRingModule.compLieHom H d
  letI : LieModule ℂ h H := LieModule.compLieHom H d
  letI : Module.Finite ℂ H := Module.Finite.of_injective H.subtype Subtype.val_injective
  obtain ⟨j, _, hju, hjP⟩ := hEndPositiveHighestEmbedding φ T u hu hp hpnil
  have hjH (Y : minusculeCartan (I := Fin 1)) (v : U) :
      Q Y.val (j v) = minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) Y • j v := by
    apply hEndPositiveEmbeddingNegative φ T j hjP Y.val
    simpa only [hju] using hn Y
  have hjE (X : minusculePositiveAlgebra 0) (v : U) : Q X.val (j v) = 0 := by
    have hzero : Q X.val (j (Pi.single (.inl 0) 1)) = (0 : ℂ) • j (Pi.single (.inl 0) 1) :=
      ((congrArg (Q X.val) hju).trans (hnnil X)).trans (zero_smul ℂ (j (Pi.single (.inl 0) 1))).symm
    exact (hEndPositiveEmbeddingNegative φ T j hjP X.val 0
      hzero v).trans (zero_smul ℂ (j v))
  let jH : H := ⟨j, hjP⟩
  have hjne : jH ≠ 0 := by
    intro hz
    have he := congrArg (fun f : H ↦ f.val (Pi.single (.inl 0) 1)) hz
    change j (Pi.single (.inl 0) 1) = 0 at he
    exact hu (hju.symm.trans he)
  have hhighest : IsHighestWeightVector (minusculeCartan (I := Fin 1))
      (minusculePositiveAlgebra 0)
      (minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ))) jH := by
    refine ⟨hjne, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro Y
      apply Subtype.ext
      refine LinearMap.ext fun v ↦ ?_
      exact hjH Y v
    · intro X hX
      apply Subtype.ext
      refine LinearMap.ext fun v ↦ ?_
      exact hjE ⟨X, hX⟩ v
  let M := LieSubmodule.lieSpan ℂ h {jH}
  let jM : M := ⟨jH, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  let f : M →ₗ[ℂ] U →ₗ[ℂ] T :=
    H.subtype.comp M.incl.toLinearMap
  let E : U ⊗[ℂ] M →ₗ[ℂ] T := tensorEvaluation f
  have hEP (X : g) (w : U ⊗[ℂ] M) :
      E (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (E w) :=
    symplecticDefiningHom_evaluation_left (P := P) (Q := Q) (hEndModelActionsCommute φ T) X M w
  have hEQ (Y : h) (w : U ⊗[ℂ] M) :
      E (TensorProduct.map LinearMap.id (LieModule.toEnd ℂ h M Y) w) = Q Y (E w) :=
    symplecticDefiningHom_evaluation_right (P := P) (Q := Q) (hEndModelActionsCommute φ T) Y M w
  let L := LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × h
  letI : LieRingModule L T := LieRingModule.compLieHom T R
  letI : LieModule ℂ L T := LieModule.compLieHom T R
  letI : LieModule.IsIrreducible ℂ L T := hEndDetectedProductIrreducibility φ T hi
  have hsplit (X : L) : R X = P ((endPositiveStandardEquiv m).symm X.1) + Q X.2 := by
    have he : X = ((endPositiveStandardEquiv m) ((endPositiveStandardEquiv m).symm X.1), (0 : h)) +
        ((0 : LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ), X.2) := by
      rw [LieEquiv.apply_symm_apply]
      exact Prod.ext (add_zero _).symm (zero_add _).symm
    exact (congrArg R he).trans (map_add R _ _)
  let v : U := Pi.single (.inl 0) 1
  have hv : jH.val v ≠ 0 := fun he ↦ hu (hju.symm.trans he)
  have hsurj : Function.Surjective E := by
    refine surjective_of_stable_range_of_irreducible (𝔩 := L) E (v ⊗ₜ[ℂ] jM) hv fun X w ↦ ?_
    refine ⟨TensorProduct.map
        (minusculeDefiningLieHom ((endPositiveStandardEquiv m).symm X.1)) LinearMap.id w +
      TensorProduct.map LinearMap.id (LieModule.toEnd ℂ h M X.2) w, ?_⟩
    exact (map_add E _ _).trans ((congrArg₂ (· + ·)
      (hEP ((endPositiveStandardEquiv m).symm X.1) w) (hEQ X.2 w)).trans
        (LinearMap.congr_fun (hsplit X).symm (E w)))
  letI : Module.Finite ℂ M := Module.Finite.of_injective M.incl.toLinearMap Subtype.val_injective
  letI : LieModule.IsIrreducible ℂ h M :=
    isIrreducible_lieSpan_symplectic_highest _ jH hhighest
  have hjM : IsHighestWeightVector (minusculeCartan (I := Fin 1))
      (minusculePositiveAlgebra 0)
      (minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ))) jM :=
    highestWeightVector_of_injective_lieHom _ _ _ M.incl
      (fun _ _ he ↦ Subtype.ext he) jM hhighest
  refine (symplecticRankOne_symmetricPowerEquiv r jM hjM).elim fun e he ↦ ?_
  let eTensor := TensorProduct.congr (LinearEquiv.refl ℂ U) e
  let J := E.comp eTensor.toLinearMap
  have hJ : Function.Surjective J := hsurj.comp eTensor.surjective
  have hpositive (X : g) (w : U ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) :
      J (TensorProduct.map (minusculeDefiningLieHom X) LinearMap.id w) = P X (J w) := by
    exact tensorEquivariance_comp_congr E e (minusculeDefiningLieHom X)
      LinearMap.id LinearMap.id (P X) (fun _ ↦ rfl) (hEP X) w
  have hnegative (Y : h) (w : U ⊗[ℂ] Sym[ℂ]^r (ℂ × ℂ)) :
      J (TensorProduct.map LinearMap.id
        (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y) w) =
          Q Y (J w) := by
    exact tensorEquivariance_comp_congr E e LinearMap.id
      (quaternionicCompactMatrixAction 1 (quaternionicCompactLineSymmetric r) Y)
      (LieModule.toEnd ℂ h M Y) (Q Y) (he Y) (hEQ Y) w
  exact ⟨J,hJ,hpositive,hnegative⟩

end ClassicalFPP.SectionFive.Chamber
