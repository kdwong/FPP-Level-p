import AlgebraicFPP.Symplectic.HCLines
import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourPrescribedQuotientObstruction
import ClassicalFPP.PairTrivialCoefficients
import Mathlib.RingTheory.SimpleModule.Rank

/-! An irreducible family with the indicated compact type which cannot
have the sign conclusion in the enlarged trivial-line case. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.RationalComodule
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

private theorem trivial_type_and_action {A g : Type}
    [CommRing A] [HopfAlgebra ℝ A] [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g]
    [LieAlgebra.IsSemisimple ℝ g] {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation] (D : CompactWeightData P) :
    ∃ (δ : CompactType A) (Y : Representations.{0} P.pairCoordinates),
      D.IsHighestWeight δ 0 ∧ Y.IsIrreducible ∧ δ.Occurs Y.coaction ∧
        HasFiniteMultiplicities Y.coaction ∧ Module.finrank ℂ Y.V = 1 := by
  let V := Fin 1 → ℂ
  let Y := Representations.trivialCoefficients P.pairCoordinates (ModuleCat.of ℂ V)
  letI : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A) V := Y.coaction
  letI : Module.Finite ℂ V := inferInstanceAs (Module.Finite ℂ (Fin 1 → ℂ))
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
  let δ : CompactType A := ⟨1, Y.coaction, inferInstance, hs⟩
  let u : V := fun _ ↦ 1
  have hu : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hzero (X) (v : V) : Y.action X v = (0 : V) := rfl
  refine ⟨δ, Y, ?_, Representations.irreducible_of_line _ (by change Module.finrank ℂ V = 1; simp [V]), ?_,
    finiteMultiplicity_of_finite_space (V := V) Y.coaction, by change Module.finrank ℂ V = 1; simp [V]⟩
  · refine ⟨u, hu, ?_, ?_⟩
    · intro H
      exact (LinearMap.congr_fun (Representations.differential (P := P.pairCoordinates) Y (inc H)) u).symm.trans
        ((hzero _ _).trans (zero_smul ℂ u).symm)
    · intro U
      exact (LinearMap.congr_fun (Representations.differential (P := P.pairCoordinates) Y (inc U)) u).symm.trans (hzero _ _)
  · exact ⟨TauCeti.Comodule.Hom.id ℂ (ℂ ⊗[ℝ] A) V, fun h ↦ hu (LinearMap.congr_fun h u)⟩

local notation "C" => compactSymplecticCoordinateAlgebra 1
local notation "P" => originalSymplecticCartanPair 1
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "zeroRay" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)

/-- In rank one the constant trivial family has the required highest
weight zero, irreducibility and finite compact multiplicities, but it
cannot have both signs, even for the zero ambient weight. -/
theorem exists_trivial_family_without_prescribed_signs :
    ∃ (δ : CompactType C) (Q : Ray → Representations.{0} (P).pairCoordinates),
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
    [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g] (P₀ : CartanPair A g) [ρP₀ : P₀.pairCoordinates.Presentation]

private abbrev trivialLineHC : HC.{0} ρP₀.pair :=
  let M := Representations.trivialCoefficients P₀.pairCoordinates (ModuleCat.of ℂ ℂ)
  ⟨M, M.isHC_iff.mpr (M.harishChandra_of_line (by
    change Module.finrank ℂ ℂ = 1
    exact Module.finrank_self ℂ))⟩

private theorem trivialLineHC_simple : (ABPTV.inCoordinates ρP₀ (trivialLineHC P₀)).IsIrreducible := by
  apply Representations.irreducible_of_line
  change Module.finrank ℂ ℂ = 1
  exact Module.finrank_self ℂ

private theorem trivialLineHC_unitary : ABPTV.IsUnitarizable ρP₀ (trivialLineHC P₀) := by
  let H := trivialLineHC P₀
  have he (k : A →ₐ[ℝ] ℝ) (v : ℂ) : ABPTV.actAtRealPoint ρP₀ H k v = v :=
    Representations.trivialCoefficients_atPoint P₀.pairCoordinates (complexPoint A k) (ModuleCat.of ℂ ℂ) v
  let b : ℂ →ₗ⋆[ℂ] ℂ →ₗ[ℂ] ℂ := innerₛₗ ℂ
  have hb (x : ℂ) (hx : x ≠ 0) : 0 < (b x x).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hx
  refine ⟨⟨b, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨fun (x y : ℂ) ↦ inner_conj_symm (𝕜 := ℂ) y x⟩
  · intro k v w
    rw [he, he]
  · intro Y v w
    change b 0 w + b v 0 = 0
    simp
  · exact fun v hv ↦ hb v hv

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
    ∃ (e : Fin 0 ⊕ Sigma I ≃ Fin 1) (H : HC.{0} (splitSymplecticPresentation 0).pair)
      (δ : CompactType C) (Q : Ray → Representations.{0} (P).pairCoordinates),
      (ABPTV.inCoordinates (splitSymplecticPresentation 0) H).IsIrreducible ∧ ABPTV.IsUnitarizable (splitSymplecticPresentation 0) H ∧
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
          (lemma47SplitInducingCoefficient e d hd he 1 k (fun i ↦ Fin.elim0 i) (ABPTV.inCoordinates (splitSymplecticPresentation 0) H)) δ Q) := by
  let H := trivialLineHC (originalSymplecticCartanPair 0)
  obtain ⟨δ, Q, hd, hQ, hδ, hf, hdim, _⟩ := exists_trivial_family_without_prescribed_signs
  have hi : (ABPTV.inCoordinates (splitSymplecticPresentation 0) H).IsIrreducible := trivialLineHC_simple _
  have hu : ABPTV.IsUnitarizable (splitSymplecticPresentation 0) H := trivialLineHC_unitary _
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
      originalCompactMatrixAction 0 (ABPTV.inCoordinates (splitSymplecticPresentation 0) H).coaction X (1 : ℂ) =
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
    (fun i ↦ Fin.elim0 i) H hi hu (1 : ℂ) (one_ne_zero : (1 : ℂ) ≠ 0) hs (fun _ ↦ rfl) δ (fun _ ↦ 0) hd'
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
