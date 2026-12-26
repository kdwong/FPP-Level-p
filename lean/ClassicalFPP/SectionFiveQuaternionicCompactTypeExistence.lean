import ClassicalFPP.SectionFiveQuaternionicSignedOccurrence
import ClassicalFPP.SectionFiveQuaternionicProductHighest
import ClassicalFPP.SectionFiveQuaternionicRowWeight
import Mathlib.RingTheory.SimpleModule.Rank

/-! Existence of the compact symplectic types used in the retained datum. -/

noncomputable section
open LieAlgebra LieModule Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open ClassicalFPP.SectionSix
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFive

attribute [local instance] LieRing.ofAssociativeRing

/-- The one-dimensional trivial rational compact type. -/
def trivialRationalCompactType (A : Type*) [CommRing A] [HopfAlgebra ℝ A] : CompactType A where
  dim := 1
  action := TauCeti.Comodule.trivial
  simple := by
    letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) (Fin 1 → ℂ) := TauCeti.Comodule.trivial
    letI : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.mpr (by simp)
    refine ⟨inferInstance, fun S ↦ ?_⟩
    rcases eq_bot_or_eq_top S.carrier with hS | hS
    · left
      apply TauCeti.Subcomodule.ext
      intro v
      change v ∈ S.carrier ↔ v = 0
      simp only [hS, Submodule.mem_bot]
    · right
      apply TauCeti.Subcomodule.ext
      intro v
      change v ∈ S.carrier ↔ True
      simp only [hS, Submodule.mem_top, iff_true]

private theorem trivial_lieAction {A V : Type*} [CommRing A] [HopfAlgebra ℝ A]
    [AddCommGroup V] [Module ℂ V]
    (D : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A)) (v : V) :
    letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V := TauCeti.Comodule.trivial
    lieAction V D v = 0 := by
  change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] A) D)
    (v ⊗ₜ[ℂ] (1 : ℂ ⊗[ℝ] A)) = 0
  have hz : tangentFunctional (ℂ ⊗[ℝ] A) D 1 = 0 := by
    change Coalgebra.counit (R := ℂ) (D.val 1) = 0
    simp
  rw [LinearMap.tensorComponent_tmul, hz, zero_smul]

private theorem trivialCompactType_factor_highest (p : ℕ) :
    OriginalCompactTypeHighest p
      (trivialRationalCompactType (quaternionicCompactCoordinateAlgebra (p + 1))) 0 := by
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactCoordinateAlgebra (p + 1))
      (Fin 1 → ℂ) := TauCeti.Comodule.trivial
  let d := (lieAction (Fin 1 → ℂ)).comp
    (quaternionicCompactDefiningLieEquiv (p + 1)).symm.toLieHom
  letI : LieRingModule (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin 1 → ℂ) :=
    LieRingModule.compLieHom _ d
  letI : LieModule ℂ (LieAlgebra.Symplectic.sp (Fin (p + 1)) ℂ) (Fin 1 → ℂ) :=
    LieModule.compLieHom _ d
  change ∃ v : Fin 1 → ℂ, IsHighestWeightVector
    (minusculeCartan (I := Fin (p + 1))) (minusculePositiveAlgebra p) 0 v
  refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
  · intro he
    have h := congrFun he (0 : Fin 1)
    exact one_ne_zero h
  · apply (LieModule.mem_weightSpace _ _).mpr
    intro H
    change lieAction (Fin 1 → ℂ) _ _ = (0 : ℂ) • _
    exact (trivial_lieAction _ _).trans (zero_smul ℂ _).symm
  · intro X _
    exact trivial_lieAction _ _

/-- Every dominant nonnegative integral row is realized by an original
rational compact symplectic type. The proof repeatedly applies the already
proved minuscule tensor occurrence theorem. -/
theorem exists_originalCompactType_highest_row (p : ℕ)
    (lam : Weight (p + 1)) (hlam : Antitone lam) :
    ∃ τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
      OriginalCompactTypeHighest p τ (minusculeRowWeight (fun i ↦ (lam i : ℂ))) := by
  classical
  suffices ∀ n, ∀ lam : Weight (p + 1), (∑ i, lam i) = n → Antitone lam →
      ∃ τ : CompactType (quaternionicCompactCoordinateAlgebra (p + 1)),
        OriginalCompactTypeHighest p τ (minusculeRowWeight (fun i ↦ (lam i : ℂ))) from
    this _ lam rfl hlam
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro lam hn hlam
    by_cases hz : ∀ i, lam i = 0
    · refine ⟨trivialRationalCompactType _, ?_⟩
      simpa only [hz, Nat.cast_zero, minusculeRowWeight, zero_smul, Finset.sum_const_zero]
        using trivialCompactType_factor_highest p
    let J := Finset.univ.filter (fun i ↦ 0 < lam i)
    have hJ : J.Nonempty := by
      obtain ⟨i, hi⟩ := not_forall.mp hz
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hi⟩⟩
    let i := J.max' hJ
    have hi : 0 < lam i := (Finset.mem_filter.mp (J.max'_mem hJ)).2
    have hmax (j : Fin (p + 1)) (hj : 0 < lam j) : j ≤ i :=
      Finset.le_max' J j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    let mu : Weight (p + 1) := fun j ↦ if j = i then lam j - 1 else lam j
    have hmu : Antitone mu := by
      intro j k hjk
      by_cases hj : j = i
      · by_cases hk : k = i
        · simp only [mu, if_pos hj, if_pos hk, hj, hk, le_refl]
        · have hk0 : lam k = 0 := by
            by_contra hk0
            exact hk (le_antisymm (hmax k (Nat.pos_of_ne_zero hk0)) (hj ▸ hjk))
          simp only [mu, if_pos hj, if_neg hk, hk0, Nat.zero_le]
      · by_cases hk : k = i
        · simp only [mu, if_neg hj, if_pos hk]
          exact (Nat.sub_le _ _).trans (hlam hjk)
        · simpa only [mu, if_neg hj, if_neg hk] using hlam hjk
    have hless : (∑ j, mu j) < n := by
      rw [← hn]
      apply Finset.sum_lt_sum
      · intro j _
        dsimp [mu]
        split_ifs <;> omega
      · exact ⟨i, Finset.mem_univ _, by simpa [mu] using Nat.sub_lt hi (by decide : 0 < 1)⟩
    obtain ⟨τ, hτ⟩ := ih _ hless mu rfl hmu
    have hshift : minusculeShift mu (.inl i) = fun j ↦ (lam j : ℤ) := by
      funext j
      by_cases hj : j = i
      · subst j
        change ((if i = i then lam i - 1 else lam i : ℕ) : ℤ) +
          (if i = i then 1 else 0) = (lam i : ℤ)
        simp only [if_pos rfl]
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ lam i from hi))
      · simp [minusculeShift, mu, hj]
    have hs : Antitone (minusculeShift mu (.inl i)) ∧
        ∀ j, 0 ≤ minusculeShift mu (.inl i) j := by
      rw [hshift]
      refine ⟨fun j k hjk ↦ ?_, fun j ↦ Nat.cast_nonneg _⟩
      change (lam k : ℤ) ≤ (lam j : ℤ)
      exact_mod_cast hlam hjk
    obtain ⟨σ, _, hσ⟩ := originalCompactType_signed_weightedType_occurs τ mu hmu hτ (.inl i) hs
    refine ⟨σ, ?_⟩
    have he : (fun j ↦ (mu j : ℂ) + if j = i then 1 else 0) =
        fun j ↦ (lam j : ℂ) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [mu, if_pos rfl]
        exact_mod_cast (Nat.sub_add_cancel (show 1 ≤ lam i from hi))
      · simp [mu, hj]
    have hw : minusculeRowWeight (fun j ↦ (mu j : ℂ)) + minusculeSignedWeight (.inl i) =
        minusculeRowWeight (fun j ↦ (lam j : ℂ)) := by
      calc
        _ = minusculeRowWeight (fun j ↦ (mu j : ℂ) + if j = i then 1 else 0) := by
          simp [minusculeRowWeight, minusculeSignedWeight, add_smul,
            Finset.sum_add_distrib, ite_smul]
        _ = _ := congrArg minusculeRowWeight he
    exact (congrArg (OriginalCompactTypeHighest p σ) hw).mp hσ

private local instance (a b : ℕ) :
    IsKilling ℝ (quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin b))) :=
  quaternionicSymplecticRealLie_isKilling _ (signaturePlaneSign_square _ _)
private local instance (a b : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] quaternionicSymplecticRealLie (signaturePlaneSign (Fin a) (Fin b))) :=
  isKilling_complexification
private local instance (a b : ℕ) : IsKilling ℂ (originalQuaternionicSymplecticCartanPair a b).k :=
  originalQuaternionicCompact_isKilling a b

/-- The trivial compact type has highest weight zero in every original rank. -/
theorem originalQuaternionic_trivialCompactType_highest_zero (a b : ℕ) :
    (originalQuaternionicCompactWeightData a b).IsHighestWeight
      (trivialRationalCompactType (quaternionicCompactProductCoordinateAlgebra a b)) 0 := by
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a b)
      (Fin 1 → ℂ) := TauCeti.Comodule.trivial (R := ℂ)
        (C := ℂ ⊗[ℝ] quaternionicCompactProductCoordinateAlgebra a b) (M := Fin 1 → ℂ)
  rw [isHighestWeight_iff_compactRationalLieAction]
  refine ⟨fun _ ↦ 1, ?_, ?_, ?_⟩
  · intro he
    exact one_ne_zero (congrFun he (0 : Fin 1))
  · intro H
    change lieAction (Fin 1 → ℂ) _ _ = (0 : ℂ) • _
    exact (trivial_lieAction _ _).trans (zero_smul ℂ _).symm
  · intro X
    exact trivial_lieAction _ _

/-- The compact type $(0^a\mid\lambda)$ exists for every retained pair
of ranks, including the case of an empty second row. -/
theorem exists_originalQuaternionic_zero_left_highest_row (a b : ℕ) (hba : b ≤ a)
    (lam : Weight b) (hlam : Antitone lam) :
    ∃ δ : CompactType (quaternionicCompactProductCoordinateAlgebra a b),
      (originalQuaternionicCompactWeightData a b).IsHighestWeight δ
        (originalQuaternionicRowWeight a b (0 : Weight a) lam) := by
  cases b with
  | zero =>
    refine ⟨trivialRationalCompactType _, ?_⟩
    have hw : originalQuaternionicRowWeight a 0 (0 : Weight a) lam = 0 := by
      calc
        _ = originalQuaternionicCompactWeightEquiv a 0 (0, 0) := by
          simp [originalQuaternionicRowWeight, minusculeRowWeight]
        _ = 0 := (originalQuaternionicCompactWeightEquiv a 0).map_zero
    rw [hw]
    exact originalQuaternionic_trivialCompactType_highest_zero a 0
  | succ q =>
    cases a with
    | zero => omega
    | succ p =>
      obtain ⟨τ, hτ⟩ := exists_originalCompactType_highest_row p (0 : Weight (p + 1)) antitone_const
      obtain ⟨η, hη⟩ := exists_originalCompactType_highest_row q lam hlam
      let A := quaternionicCompactCoordinateAlgebra (p + 1)
      let B := quaternionicCompactCoordinateAlgebra (q + 1)
      let e₁ : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) →*
          WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) := MonoidHom.id _
      let e₂ : WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) →*
          WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) := MonoidHom.id _
      have h₁ : SeparatingPointFamily (fun g ↦ (e₁ g).ofConv) :=
        fun x y h ↦ quaternionicCompactAlgebraicPointsSeparate (p + 1) x y
          (fun f ↦ h (WithConv.toConv f))
      have h₂ : SeparatingPointFamily (fun g ↦ (e₂ g).ofConv) :=
        fun x y h ↦ quaternionicCompactAlgebraicPointsSeparate (q + 1) x y
          (fun f ↦ h (WithConv.toConv f))
      obtain ⟨δ, F, hF⟩ := exists_productCompactType_rational_tensor_isomorphism
        (A₁ := quaternionicCompactCoordinateAlgebra (p + 1))
        (A₂ := quaternionicCompactCoordinateAlgebra (q + 1))
        (G := WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
        (H := WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)) e₁ e₂ h₁ h₂ τ η
      refine ⟨δ, ?_⟩
      have hτ0 : OriginalCompactTypeHighest p τ 0 := by
        simpa only [Pi.zero_apply, Nat.cast_zero, minusculeRowWeight, zero_smul,
          Finset.sum_const_zero] using hτ
      simpa only [originalQuaternionicRowWeight, Pi.zero_apply, Nat.cast_zero,
        minusculeRowWeight, zero_smul, Finset.sum_const_zero] using
        originalQuaternionic_productType_highestWeight p q τ η δ ⟨F, hF⟩
          0 (minusculeRowWeight (fun j ↦ (lam j : ℂ))) hτ0 hη

end ClassicalFPP.SectionFive
