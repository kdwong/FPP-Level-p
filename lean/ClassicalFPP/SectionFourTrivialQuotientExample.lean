import ClassicalFPP.SectionFourPrescribedQuotientObstruction
import ClassicalFPP.PairTrivialCoefficients
import Mathlib.RingTheory.SimpleModule.Rank

/-! An irreducible family with the indicated compact type which cannot
have the sign conclusion in the enlarged trivial-line case. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem finiteMultiplicity_of_finite_space {A V : Type}
    [CommRing A] [HopfAlgebra ℝ A] [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (c : RationalRepresentation A V) :
    HasFiniteMultiplicities c := by
  let _ := c
  intro n τ _
  let _ := τ
  let T := TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] A) (Fin n → ℂ) V
  let J : T →ₗ[ℂ] ((Fin n → ℂ) →ₗ[ℂ] V) :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact Module.Finite.of_injective J TauCeti.Comodule.Hom.toLinearMap_injective

private theorem trivial_type_and_action {A g : Type}
    [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [LieAlgebra.IsSemisimple ℝ g] {P : CartanPair A g} (D : CompactWeightData P) :
    ∃ (δ : CompactType A) (Y : GKModule.{0} P.pairCoordinates),
      D.IsHighestWeight δ 0 ∧ Y.IsIrreducible ∧ δ.Occurs Y.coaction ∧
        HasFiniteMultiplicities Y.coaction ∧ Module.finrank ℂ Y.V = 1 := by
  let V := Fin 1 → ℂ
  let Y := GKModule.trivialCoefficients P.pairCoordinates (ModuleCat.of ℂ V)
  let _ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V := TauCeti.Comodule.trivial
  have hs : ∀ S : TauCeti.Subcomodule ℂ (ℂ ⊗[ℝ] A) V, S = ⊥ ∨ S = ⊤ := by
    let _ : IsSimpleModule ℂ V := isSimpleModule_iff_finrank_eq_one.mpr (by simp [V])
    intro S
    rcases eq_bot_or_eq_top S.carrier with h | h
    · left
      apply TauCeti.Subcomodule.ext
      intro v
      change v ∈ S.carrier ↔ v = 0
      rw [h, Submodule.mem_bot]
    · right
      apply TauCeti.Subcomodule.ext
      intro v
      change v ∈ S.carrier ↔ True
      simp [h]
  let inc := (LieEquiv.ofInjective P.inclusion P.injective_inclusion).symm.toLieHom.comp
    (LieEquiv.ofEq P.k P.inclusion.range (congrArg SetLike.coe P.range_eq_fixed.symm)).toLieHom
  let δ : CompactType A := ⟨1, TauCeti.Comodule.trivial, inferInstance, hs⟩
  let u : V := fun _ ↦ 1
  have hu : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨δ, Y, ?_, ⟨inferInstanceAs (Nontrivial V), fun S _ ↦ hs S⟩, ?_,
    finiteMultiplicity_of_finite_space (V := V) Y.coaction, by change Module.finrank ℂ V = 1; simp [V]⟩
  · refine ⟨u, hu, ?_, ?_⟩
    · intro H
      exact (LinearMap.congr_fun (Y.differential (inc H)) u).symm.trans
        (zero_smul ℂ u).symm
    · intro U
      exact (LinearMap.congr_fun (Y.differential (inc U)) u).symm
  · exact ⟨TauCeti.Comodule.Hom.id ℂ (ℂ ⊗[ℝ] A) V, fun h ↦ hu (LinearMap.congr_fun h u)⟩

local notation "C" => compactSymplecticCoordinateAlgebra 1
local notation "P" => originalSymplecticCartanPair 1
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

/-- In rank one the constant trivial family has the required highest
weight zero, irreducibility and finite compact multiplicities, but it
cannot have both signs, even for the zero ambient weight. -/
theorem exists_trivial_family_without_prescribed_signs :
    ∃ (δ : CompactType C) (Q : Ray → GKModule.{0} (P).pairCoordinates),
      (originalNativeCompactWeightData 1).IsHighestWeight δ
        (originalNativeCompactWeight 1 (fun _ ↦ 0)) ∧
      (∀ v, (Q v).IsIrreducible) ∧ (∀ v, δ.Occurs (Q v).coaction) ∧
      HasFiniteMultiplicities (Q zeroRay).coaction ∧
      Module.finrank ℂ (Q zeroRay).V = 1 ∧
      ∃ hlen, ¬ PrescribedTrivialLineSignConclusion δ Q (fun _ ↦ 0) (fun _ : Fin 1 ↦ 0) 0 0 hlen := by
  obtain ⟨δ, Y, hδ, hi, ho, hf, hd⟩ := trivial_type_and_action (originalNativeCompactWeightData 1)
  have hw : originalNativeCompactWeight 1 (fun _ ↦ 0) = 0 :=
    map_zero ((originalNativeCompactCartanBasis 1).constr ℂ)
  have hpos : positiveIndices (fun _ : Fin 1 ↦ (0 : ℤ)) = ∅ := by
    ext i
    fin_cases i
    norm_num [positiveIndices, signedContent, site]
  refine ⟨δ, fun _ ↦ Y, hw.symm ▸ hδ, fun _ ↦ hi, fun _ ↦ ho, hf, hd, ?_, fun h ↦
    h.finrank_ne_one hd⟩
  simp [hpos]

section Trivial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g]
    [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g] (P₀ : CartanPair A g)

private def trivialLineHC : HarishChandraAction P₀ ℂ where
  compactAction := TauCeti.Comodule.trivial
  lieAction := 0
  harishChandra := by
    refine (PairCoordinates.harishChandra_iff _ _ _).mpr
      ⟨(PairCoordinates.compatible_iff _ _ _).mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact (GKModule.trivialCoefficients P₀.pairCoordinates (ModuleCat.of ℂ ℂ)).differential
    · exact (GKModule.trivialCoefficients P₀.pairCoordinates (ModuleCat.of ℂ ℂ)).covariance
    · exact finiteMultiplicity_of_finite_space _
    · let _ := Module.compHom ℂ
        (UniversalEnvelopingAlgebra.lift ℂ (0 : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Module.End ℂ ℂ)).toRingHom
      let _ : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g)) ℂ :=
        ⟨fun c r v ↦ by
          let f := UniversalEnvelopingAlgebra.lift ℂ (0 : (ℂ ⊗[ℝ] g) →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
          change f (c • r) v = c • f r v
          rw [map_smul, LinearMap.smul_apply]⟩
      exact Module.Finite.of_restrictScalars_finite ℂ _ _

private theorem trivialLineHC_simple : (trivialLineHC P₀).IsIrreducible := by
  let _ := (trivialLineHC P₀).compactAction
  refine ⟨inferInstance, fun S _ ↦ ?_⟩
  rcases eq_bot_or_eq_top S.carrier with h | h
  · left
    apply TauCeti.Subcomodule.ext
    intro z
    change z ∈ S.carrier ↔ z = 0
    rw [h, Submodule.mem_bot]
  · right
    apply TauCeti.Subcomodule.ext
    intro z
    change z ∈ S.carrier ↔ True
    simp [h]

private theorem trivialLineHC_unitary : (trivialLineHC P₀).IsUnitarizable := by
  let H := trivialLineHC P₀
  have he (k : A →ₐ[ℝ] ℝ) (v : ℂ) : H.actAtRealPoint k v = v :=
    GKModule.trivialCoefficients_atPoint P₀.pairCoordinates (complexPoint A k) (ModuleCat.of ℂ ℂ) v
  refine ⟨⟨innerₛₗ ℂ, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun x y ↦ inner_conj_symm (𝕜 := ℂ) y x⟩
  · intro k v w
    rw [he, he]
  · intro Y v w
    change innerₛₗ ℂ 0 w + innerₛₗ ℂ v 0 = 0
    simp
  · intro v hv
    change 0 < (innerₛₗ ℂ v v).re
    exact (re_inner_self_pos (𝕜 := ℂ)).mpr hv

end Trivial

section OneMovingLine
local notation "J" => Lemma47SplitBlock 0 0 1
local notation "I" => @lemma47SplitBlockAxes 0 0 1
local notation "w" => OrdinaryInduction.splitDiagonalWeights (R := ℝ) («I» := Fin 1)

private def singleAxis : Fin 0 ⊕ Sigma I ≃ Fin 1 where
  toFun _ := 0
  invFun _ := .inr ⟨.inr (.inr 0), 0⟩
  left_inv := by
    rintro (i | ⟨i | (i | i), j⟩)
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · fin_cases i
      change Fin 1 at j
      fin_cases j
      rfl
  right_inv _ := Subsingleton.elim _ _

private def singleSlot : EnlargedCompactWeight.Coordinates 0 0 1 0 ≃ Fin 1 :=
  Fintype.equivOfCardEq (by simp [EnlargedCompactWeight.Coordinates])

set_option maxHeartbeats 1200000
set_option maxRecDepth 2600

/-- With one moving line of exponent two, the other hypotheses of the
algebraic Proposition 4.10 do not imply that the prescribed normalized
intertwining data exist for an arbitrary family containing the trivial
compact type. The trivial family is one such counterexample. -/
theorem exists_family_without_prescribed_intertwiners :
    ∃ (e : Fin 0 ⊕ Sigma I ≃ Fin 1) (H : HarishChandraAction (originalSymplecticCartanPair 0) ℂ)
      (δ : CompactType C) (Q : Ray → GKModule.{0} (P).pairCoordinates),
      H.IsIrreducible ∧ H.IsUnitarizable ∧
      (originalNativeCompactWeightData 1).IsHighestWeight δ
        (originalNativeCompactWeight 1 (fun _ ↦ 0)) ∧
      (∀ v, (Q v).IsIrreducible) ∧ (∀ v, δ.Occurs (Q v).coaction) ∧
      HasFiniteMultiplicities (Q zeroRay).coaction ∧
      Module.finrank ℂ (Q zeroRay).V = 1 ∧
      let S : Finset (Fin 1) := Finset.univ
      let k : Fin 0 → ℕ := Fin.elim0
      let t : J → ℂ := fun _ ↦ 2
      ¬ ∀ (d : J → ℝ) (hd : ∀ i, 0 < d i) (he : Function.Injective d)
        (s : ComplementaryWallSequence (lemma47SplitAxis I e d) (S.map (plateauTrivialLineAxis e)))
        (href : ∀ i j : Fin 1 ⊕ Fin 1,
          w (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) i <
            w (trivialLineMovingGrading (S.map (plateauTrivialLineAxis e))) j →
          w (lemma47SplitAxis I e d) i < w (lemma47SplitAxis I e d) j),
        Nonempty (PrescribedTrivialLineKnappSteinData e d hd he S k t s href
          (lemma47SplitInducingCoefficient e d hd he 1 k (fun i ↦ Fin.elim0 i) H.toGKModule) δ Q) := by
  let H := trivialLineHC (originalSymplecticCartanPair 0)
  obtain ⟨δ, Q, hd, hQ, hδ, hf, hdim, _⟩ := exists_trivial_family_without_prescribed_signs
  have hi : H.IsIrreducible := trivialLineHC_simple _
  have hu : H.IsUnitarizable := trivialLineHC_unitary _
  refine ⟨singleAxis, H, δ, Q, hi, hu, hd, hQ, hδ, hf, hdim, ?_⟩
  intro S k t hKS
  let μ : Fin 1 → ℤ := fun _ ↦ 0
  have hpos : positiveIndices μ = ∅ := by
    ext i
    fin_cases i
    norm_num [μ, positiveIndices, signedContent, site]
  have hneg : negativeIndices μ = ∅ := by
    ext i
    fin_cases i
    norm_num [μ, negativeIndices, signedContent, site]
  have hs : ∀ X : Matrix (Fin 0) (Fin 0) ℂ,
      originalCompactMatrixAction 0 H.compactAction X 1 =
        ((((0 + 1 : ℕ) : ℂ)) * X.trace) • (1 : ℂ) := by
    intro X
    have hx : X = 0 := by ext i; exact Fin.elim0 i
    rw [hx, map_zero, LinearMap.zero_apply, Matrix.trace_zero, mul_zero, zero_smul]
  have he : ∀ i, (0 : ℤ) = (EnlargedCompactWeight.original (m := 0) (j := 0) (b := 1)
      1 k).row (singleSlot.symm i) := by
    intro i
    rcases singleSlot.symm i with ((i | i) | ((i | i) | i))
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · norm_num [EnlargedCompactWeight.row, EnlargedCompactWeight.original]
    · exact Fin.elim0 i
  have hd' : (originalNativeCompactWeightData 1).IsHighestWeight δ
      (originalNativeCompactWeight 1 (fun _ ↦ ((0 : ℤ) : ℂ))) := by simpa using hd
  exact prescribedKnappStein_initial_finrank_ne_one (r := 0) (p := 0) singleAxis k
    (fun i ↦ Fin.elim0 i) H hi hu 1 one_ne_zero hs (fun _ ↦ rfl) δ (fun _ ↦ 0) hd'
    singleSlot he S 0 (Finset.mem_univ _) t μ (fun _ _ _ ↦ le_rfl)
    (by simp [IsUpperPlateau, hpos]) (by simp) (by simp [hpos])
    (by simp [μ, show positiveIndices (fun _ : Fin 1 ↦ (0 : ℤ)) = ∅ from hpos,
      show negativeIndices (fun _ : Fin 1 ↦ (0 : ℤ)) = ∅ from hneg]) 0 2 le_rfl
    (by norm_num) (by norm_num) (by intros; norm_num [t])
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (by simp [S]) (by
      intro i
      change (starRingEnd ℂ) 2 = 2
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one])
    Q hQ hδ hf hKS hdim

end OneMovingLine

end ClassicalFPP.SectionFour
