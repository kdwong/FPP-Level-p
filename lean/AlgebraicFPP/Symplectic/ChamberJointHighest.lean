import ClassicalFPP.SectionFiveExchangeHighestExistence
import ClassicalFPP.SectionFiveMinusculeDefiningCyclic
import ClassicalFPP.SectionFiveExchangePlaneEmbedding
import ClassicalFPP.HighestWeightZero
import ClassicalFPP.SectionFiveHighestSubmodule
import ClassicalFPP.HighestVectorInjective

/-! Commuting highest vectors, trivial summands and scalars on the defining representation. -/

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

variable {m : ℕ}

abbrev endPositiveStandardEquiv (m : ℕ) : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ ≃ₗ⁅ℂ⁆
    LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ :=
  symplecticCoordinateLieEquiv (finCongr (Nat.add_comm m 1))

theorem hCommutingHighest {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
    [Nontrivial T] (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (Q : LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (hcommute : ∀ X Y, Commute (P X) (Q Y)) :
    ∃ ξ : Weight (m + 1), Antitone ξ ∧ ∃ r : ℕ, ∃ u : T, u ≠ 0 ∧
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) ∧
      (∀ X : minusculePositiveAlgebra m, P X.val u = 0) ∧
      (∀ H : minusculeCartan (I := Fin 1), Q H.val u =
        minusculeRowWeight (fun _ : Fin 1 ↦ (r : ℂ)) H • u) ∧
      (∀ X : minusculePositiveAlgebra 0, Q X.val u = 0) := by
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) T :=
    LieRingModule.compLieHom T P
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) T :=
    LieModule.compLieHom T P
  obtain ⟨ξ, hξ, v, hv⟩ := exists_symplectic_dominant_highest_vector m (M := T)
  have hcartan (H : minusculeCartan (I := Fin (m + 1))) : P H.val v =
      minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • v :=
    (LieModule.mem_weightSpace _ _).mp hv.2.1 H
  have hnil (X : minusculePositiveAlgebra m) : P X.val v = 0 :=
    hv.2.2 X.val X.property
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin 1) ℂ) T := LieRingModule.compLieHom T Q
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) T := LieModule.compLieHom T Q
  let positiveEnd (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) :
      T →ₗ⁅ℂ,LieAlgebra.Symplectic.sp (Fin 1) ℂ⁆ T :=
    { P X with map_lie' := fun {Y u} ↦
        congrArg (fun A : Module.End ℂ T ↦ A u) (hcommute X Y).eq }
  let K : LieSubmodule ℂ (LieAlgebra.Symplectic.sp (Fin 1) ℂ) T :=
    (⨅ H : minusculeCartan (I := Fin (m + 1)),
      (positiveEnd H.val -
        (minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H) • LieModuleHom.id).ker) ⊓
      (⨅ X : minusculePositiveAlgebra m, (positiveEnd X.val).ker)
  have hKmem (u : T) : u ∈ K ↔
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u =
        minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) ∧
        (∀ X : minusculePositiveAlgebra m, P X.val u = 0) := by
    simp only [K, LieSubmodule.mem_inf, LieSubmodule.mem_iInf, LieModuleHom.mem_ker]
    change ((∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u -
      minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u = 0) ∧
        (∀ X : minusculePositiveAlgebra m, P X.val u = 0)) ↔ _
    simp only [sub_eq_zero]
  have hvK : v ∈ K := (hKmem v).mpr ⟨hcartan, hnil⟩
  letI : Nontrivial K := ⟨⟨⟨v, hvK⟩, 0, by
    intro he
    exact hv.1 (congrArg Subtype.val he)⟩⟩
  letI : Module.Finite ℂ K := Module.Finite.of_injective K.incl.toLinearMap Subtype.val_injective
  obtain ⟨ζ, _, u, hu⟩ := exists_symplectic_dominant_highest_vector 0 (M := K)
  refine ⟨ξ, hξ, ζ 0, u.val, ?_, ((hKmem u.val).mp u.property).1,
    ((hKmem u.val).mp u.property).2, ?_, ?_⟩
  · intro hzero
    exact hu.1 (Subtype.ext hzero)
  · intro H
    have h := congrArg Subtype.val ((LieModule.mem_weightSpace _ _).mp hu.2.1 H)
    change Q H.val u.val = minusculeRowWeight (fun j : Fin 1 ↦ (ζ j : ℂ)) H • u.val at h
    have hrow : (fun j : Fin 1 ↦ (ζ j : ℂ)) = fun _ : Fin 1 ↦ (ζ 0 : ℂ) := by
      funext j
      exact congrArg (fun i ↦ (ζ i : ℂ)) (Subsingleton.elim j 0)
    rw [hrow] at h
    exact h
  · intro X
    exact congrArg Subtype.val (hu.2.2 X.val X.property)

theorem hZeroHighestFixed {T : Type} [AddCommGroup T] [Module ℂ T] [Module.Finite ℂ T]
    (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T) :
    ∀ u : T, u ≠ 0 →
      (∀ H : minusculeCartan (I := Fin (m + 1)), P H.val u = 0) →
      (∀ X : minusculePositiveAlgebra m, P X.val u = 0) →
      ∀ X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ, P X u = 0 := by
  intro u hu hcartan hnil
  let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
  letI : LieRingModule g T := LieRingModule.compLieHom T P
  letI : LieModule ℂ g T := LieModule.compLieHom T P
  have hhighest : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (minusculePositiveAlgebra m) 0 u := by
    refine ⟨hu, (LieModule.mem_weightSpace _ _).mpr ?_, ?_⟩
    · intro H
      rw [LinearMap.zero_apply, zero_smul]
      exact hcartan H
    · intro X hX
      exact hnil ⟨X, hX⟩
  let N := LieSubmodule.lieSpan ℂ g {u}
  let uN : N := ⟨u, LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  letI : Module.Finite ℂ N := Module.Finite.of_injective N.incl.toLinearMap Subtype.val_injective
  letI : LieModule.IsIrreducible ℂ g N := isIrreducible_lieSpan_symplectic_highest 0 u hhighest
  have hhighestN : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (minusculePositiveAlgebra m) 0 uN :=
    highestWeightVector_of_injective_lieHom _ _ _ N.incl
      (fun _ _ he ↦ Subtype.ext he) uN hhighest
  obtain ⟨_, _, H, _, _, hregular, hpositive⟩ := exists_minusculePositiveAlgebra m
  have hroot : IsHighestWeightVector (minusculeCartan (I := Fin (m + 1)))
      (positiveRootSubalgebra (minusculeCartan (I := Fin (m + 1))) H) 0 uN :=
    hpositive ▸ hhighestN
  obtain ⟨e, _, hzero⟩ := exists_linearEquiv_of_highestWeight_zero _ H hregular uN hroot
  intro X
  have hz : ⁅X, uN⁆ = 0 := e.injective ((hzero X uN).trans (e.map_zero).symm)
  exact congrArg Subtype.val hz

theorem hLeftFactorFixed {A B T : Type} [LieRing A] [LieAlgebra ℂ A]
    [LieRing B] [LieAlgebra ℂ B] [AddCommGroup T] [Module ℂ T]
    [LieRingModule (A × B) T] [LieModule ℂ (A × B) T] [LieModule.IsIrreducible ℂ (A × B) T]
    (u : T) (hu : u ≠ 0) (hfixed : ∀ X : A, ⁅(X, (0 : B)), u⁆ = 0) :
    ∀ (X : A) (v : T), ⁅(X, (0 : B)), v⁆ = 0 := by
  let K : LieSubmodule ℂ (A × B) T :=
    { carrier := {v | ∀ X : A, ⁅(X, (0 : B)), v⁆ = 0}
      zero_mem' := fun _ ↦ lie_zero _
      add_mem' := fun {v w} hv hw X ↦ by rw [lie_add, hv X, hw X, add_zero]
      smul_mem' := fun c v hv X ↦ by rw [lie_smul, hv X, smul_zero]
      lie_mem := by
        intro Y v hv X
        have he : ⁅(X, (0 : B)), Y⁆ = (⁅X, Y.1⁆, (0 : B)) :=
          Prod.ext rfl (zero_lie Y.2)
        rw [leibniz_lie, he, hv _, hv _, lie_zero, add_zero] }
  have huK : u ∈ K := hfixed
  have hKne : K ≠ ⊥ := fun he ↦ hu ((LieSubmodule.mem_bot u).mp (he ▸ huK))
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left hKne
  intro X v
  have hv : v ∈ K := hKtop.symm ▸ (LieSubmodule.mem_top v)
  exact hv X

theorem hPositiveTotalAction {T : Type} [AddCommGroup T] [Module ℂ T]
    (R : (LieAlgebra.Symplectic.sp (Fin (1 + m)) ℂ × LieAlgebra.Symplectic.sp (Fin 1) ℂ)
      →ₗ⁅ℂ⁆ Module.End ℂ T) (ξ : Weight (m + 1)) (u : T)
    (hc : ∀ H : minusculeCartan (I := Fin (m + 1)), R ((endPositiveStandardEquiv m) H.val, 0) u =
      minusculeRowWeight (fun j ↦ (ξ j : ℂ)) H • u) :
    R ((minusculeDiagonal (fun _ : Fin (1 + m) ↦ (1 : ℂ))).val, 0) u =
      ((∑ j, ξ j : ℕ) : ℂ) • u := by
  have h := hc (minusculeDiagonal (fun _ ↦ 1))
  simp only [endPositiveStandardEquiv, symplecticCoordinateLieEquiv_diagonal,
    minusculeRowWeight_diagonal, mul_one, Nat.cast_sum] at h ⊢
  exact h

theorem hScalarOnDefining {T : Type} [AddCommGroup T] [Module ℂ T]
    (P : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (Q : LieAlgebra.Symplectic.sp (Fin 1) ℂ →ₗ⁅ℂ⁆ Module.End ℂ T)
    (hcomm : ∀ X Y, Commute (P X) (Q Y)) :
    ∀ (j : (Fin (m + 1) ⊕ Fin (m + 1) → ℂ) →ₗ[ℂ] T),
      (∀ (X : LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ) v,
        j (X.val.mulVec v) = P X (j v)) →
      ∀ (Y : LieAlgebra.Symplectic.sp (Fin 1) ℂ) (c : ℂ),
        Q Y (j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ))) = c • j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ)) →
        ∀ v, Q Y (j v) = c • j v := by
  intro j hj Y c hhighest
  let g := LieAlgebra.Symplectic.sp (Fin (m + 1)) ℂ
  let U := (Fin (m + 1) ⊕ Fin (m + 1) → ℂ)
  letI : LieRingModule g U := LieRingModule.compLieHom U minusculeDefiningLieHom
  letI : LieModule ℂ g U := LieModule.compLieHom U minusculeDefiningLieHom
  let f : U →ₗ[ℂ] T := (Q Y - c • LinearMap.id).comp j
  have hf (X : g) (v : U) : f (X.val.mulVec v) = P X (f v) := by
    have hc := LinearMap.congr_fun (hcomm X Y).eq (j v)
    change P X (Q Y (j v)) = Q Y (P X (j v)) at hc
    change Q Y (j (X.val.mulVec v)) - c • j (X.val.mulVec v) =
      P X (Q Y (j v) - c • j v)
    rw [hj, map_sub, map_smul, hc]
  let K : LieSubmodule ℂ g U :=
    { f.ker with
      lie_mem := by
        intro X v hv
        change f (X.val.mulVec v) = 0
        rw [hf]
        change f v = 0 at hv
        rw [hv, map_zero] }
  have hmem : (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ) : U) ∈ K := by
    change Q Y (j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ))) - c • j (Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ)) = 0
    exact sub_eq_zero.mpr hhighest
  have hspan : LieSubmodule.lieSpan ℂ g {(Pi.single (Sum.inl (0 : Fin (m + 1))) (1 : ℂ) : U)} ≤ K :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hmem)
  rw [minusculeDefining_lieSpan_basis_eq_top (0 : Fin (m + 1))] at hspan
  intro v
  have hv : v ∈ K := hspan (LieSubmodule.mem_top v)
  exact sub_eq_zero.mp hv

end ClassicalFPP.SectionFive.Chamber
