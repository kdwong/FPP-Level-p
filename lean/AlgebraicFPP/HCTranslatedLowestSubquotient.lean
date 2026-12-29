import SharedGK.Subquotients.Subquotients
import ClassicalFPP.TranslatedLowestSubquotient
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedCompactTypeHom
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.SectionFour
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.PairHecke TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "K" => P.compactLiePair C.ambientPoints
local notation "R" => Q.C.rootSystem
local notation "B₀" => D.weightForm
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)

/-- After a large radical translation, the determinant shift of an
ordinary lowest Levi type is lowest in any selected constituent in
which it occurs. At equal grade both ordinary costs differ by the same
amount as the corresponding Levi costs. -/
theorem selected_lowest_of_radical_translation_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ μ μ₀ «λ» : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (hμ : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ «λ»)
    (c ε : ℝ) (hc : 0 ≤ c) (hε : 0 < ε)
    (hroot : ∀ α : Q.RadicalRoot, ε ≤ B₀ (Q.rhoU.comp C.includeCompact) (C.root α.val))
    (htrans : μ = μ₀ + c • (Q.rhoU.comp C.includeCompact))
    (hlarge : D.cost μ₀ < 2 * c * ε)
    (δ : CompactType A₀) (hδ : D.IsHighestWeight δ μ) (hδocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) :
    D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ := by
  refine ⟨hδocc, μ, hδ, ?_⟩
  intro σ η hσocc hσ
  by_cases hgrade : (μ C.compactGrading).re < (η C.compactGrading).re
  · let T := P.compactTypePairLift C.ambientPoints σ
    letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
    obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D σ η hσ
    obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom_hc Z F σ hσocc
    exact (C.rightInduction_cost_gt_of_radical_translation Z hZ lam hχ τ ξ μ μ₀ «λ»
      hτ.2.1 hτ.1 hμ «hλ» c ε hc hε hroot htrans hlarge T
      (P.compactTypePairLift_irreducible C.ambientPoints σ) η v hv hcart hpos f hf hgrade).le
  · obtain ⟨υ, ζ, hυocc, hυ, he⟩ :=
      C.selected_highestWeight_inverse_of_prescribed_grading_bound_hc Eₐ Eₗ Z F lam hχ
        τ ξ hτ.2.1 hτ.1 μ hμ σ η hσ hσocc (le_of_not_gt hgrade)
    have hcost := C.shifted_cost_sub_eq_levi_cost_sub Z hZ lam hχ τ υ ξ ζ hτ.2.1 hυ hτ.1 hυocc
    rw [← hμ, ← he] at hcost
    apply sub_nonneg.mp
    rw [hcost]
    exact sub_nonneg.mpr (hτ.2.2 υ ζ hυocc hυ)

/-- A large determinant power realizes the determinant shift of a
specified lowest Levi type as an actual lowest type of an irreducible
ambient Harish--Chandra subquotient. -/
theorem exists_lowestAmbientSubquotient_of_determinantPower_hc
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (Z : Representations.{u} Q.leviPair) (hZ : Z.IsIrreducible) (hZHC : Z.IsHarishChandra)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z lam)
    (τ : LeviCompactType B) (ξ a : C.Weight)
    (hτ : C.IsLeviLowest Z τ ξ) (ha : C.IsLeviLambdaA ξ a) :
    let ω := Q.rhoU.comp C.includeCompact
    ∃ (n : ℕ) (δ : CompactType A₀) (Y : Representations.{u} P.pairCoordinates) (hY : Y.IsHarishChandra),
      let Zₙ := Q.determinantPowerLevi Z n
      let μ := ξ + (2 * (n : ℝ)) • ω + C.noncompactShift
      let «λ» := (a + (2 * (n : ℝ)) • ω) + ω
      let X : Langlands.HarishChandra.HC.{u} ρX.pair := ⟨Y,Y.isHC_iff.mpr hY⟩
      (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible ∧ Nonempty (ABPTV.BottomLayerSubquotient Q Zₙ X) ∧
      D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ ∧ D.IsHighestWeight δ μ ∧
      C.IsLambdaA μ «λ» ∧ C.ContainsLambdaAParabolic «λ» := by
  let ω := Q.rhoU.comp C.includeCompact
  let μ₀ := ξ + C.noncompactShift
  obtain ⟨ε, n, hε, hroot, hthresh⟩ := C.exists_radical_translation_threshold ξ a ha
  obtain ⟨«hλ'», hq, hcost⟩ := hthresh n le_rfl
  let c : ℝ := 2 * n
  let Zₙ := Q.determinantPowerLevi Z n
  let χ := radicalTranslationCharacter (Q := Q) n
  let τₙ := characterTwistLeviType χ.value τ
  let ξₙ := ξ + c • ω
  let μ := ξₙ + C.noncompactShift
  let «λ» := (a + c • ω) + ω
  let lamₙ := lam + (2 * (n : ℂ)) • Q.rhoU
  have hμ : μ = μ₀ + c • ω := by dsimp [μ, ξₙ, μ₀]; abel
  have «hλ» : C.IsLambdaA μ «λ» := hμ.symm ▸ «hλ'»
  have hτₙ : C.IsLeviLowest Zₙ τₙ ξₙ :=
    (C.determinantPowerLevi_lowest_iff Z hZ lam hχ n τ ξ).mpr hτ
  have hχₙ : Q.HasLeviInfinitesimalCharacter Zₙ lamₙ :=
    Q.determinantPowerLevi_hasLeviInfinitesimalCharacter Z lam n hχ
  have haₙ : C.IsLeviLambdaA ξₙ («λ» - ω) := C.isLeviLambdaA_of_weightShift μ ξₙ «λ» «hλ» hq rfl
  have hdom := C.determinantShift_compactDominant_of_leviLambdaA Eₗ τₙ ξₙ «λ»
    hτₙ.2.1 haₙ «hλ».2.1 hq
  obtain ⟨δ, hδ⟩ := C.exists_compactType_of_dominant_determinantShift τₙ ξₙ hτₙ.2.1 hdom Eₗ
  let I := Q.rightCohomologicalInduction Q.degree Zₙ
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := τₙ.action
  letI := Zₙ.coaction
  letI := δ.action
  letI := I.coaction
  obtain ⟨e⟩ := C.exists_ambientMultiplicityEquiv_leviMultiplicity Eₐ.summand Eₐ.internal Eₐ.finite
    Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
    Zₙ lamₙ hχₙ δ τₙ ξₙ hδ hτₙ.2.1 hτₙ.1
  obtain ⟨f, hf⟩ := hτₙ.1
  have hf₀ : (e.symm f).toLinearMap ≠ 0 := by
    intro hz
    have hh : e.symm f = 0 := Hom.ext (LinearMap.congr_fun hz)
    exact hf (congrArg Hom.toLinearMap (e.symm.injective (hh.trans e.symm.map_zero.symm)))
  obtain ⟨Y, S, i, q, hYirr, hi, hqY, b, _, hb⟩ :=
    I.exists_irreducible_subquotient_preserving_compact_type C.ambientPoints
      δ.action δ.simple.2 (e.symm f) hf₀
  letI := S.coaction
  letI := Y.coaction
  have hδY : δ.Occurs Y.coaction := by
    refine ⟨(toComoduleHom (morphism_intertwines q)).comp b, ?_⟩
    intro hz
    letI := δ.simple.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin δ.dim → ℂ)
    exact hv (hb ((LinearMap.congr_fun hz v).trans ((linearMap q).comp b.toLinearMap).map_zero.symm))
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hZₙfin (F : Type u) [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
      (dF : TauCeti.Comodule ℂ B F) : letI := dF; letI := Zₙ.coaction; Module.Finite ℂ (Hom ℂ B F Zₙ.V) := by
    have hfin := characterTwist_finiteMultiplicities χ.value Z.coaction
      (fun σ ↦ (Z.admissible hZHC) σ.dim σ.action σ.simple)
    have hmul : FiniteTypeMultiplicities Zₙ.coaction := by
      rw [show Zₙ.coaction = _ from Q.determinantPowerLevi_coaction Z n]
      exact fun m c hs ↦ hfin ⟨m,c,hs⟩
    exact finite_hom_finite_source Zₙ.coaction hmul F dF
  have hs := C.normalizedLevi_grading_of_occurring_highestWeight Zₙ lamₙ hχₙ τₙ ξₙ hτₙ.2.1 hτₙ.1
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  have hY : Y.IsHarishChandra :=
    harishChandra_of_simple_subquotient hYirr (M := I) ⟨S, i, q, hi, hqY⟩
      (fun m dF _ ↦ by
        let eF : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := ULift.moduleEquiv
        letI := dF
        letI := transport dF eF
        letI := C.finite_rightInduction_compactHom_of_inducing_grading Zₙ _ hs hZₙfin
          Q.degree _ (transport dF eF)
        exact Module.Finite.equiv (compactCoordinateHomEquiv dF I.coaction))
  let X : Langlands.HarishChandra.HC.{u} ρX.pair := ⟨Y,Y.isHC_iff.mpr hY⟩
  let F : ABPTV.BottomLayerSubquotient Q Zₙ X := ⟨S, i, q, hi, hqY⟩
  have hZₙ : Zₙ.IsIrreducible := isIrreducible_determinantPowerLevi Z hZ n
  have hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible := hYirr
  have hlow := C.selected_lowest_of_radical_translation_hc Eₐ Eₗ Zₙ hZₙ F lamₙ hχₙ
    τₙ ξₙ μ μ₀ «λ» hτₙ rfl «hλ» c ε (by positivity) hε hroot hμ hcost δ hδ hδY
  exact ⟨n, δ, Y, hY, hX, ⟨F⟩, hlow, hδ, «hλ», hq⟩

end ClassicalFPP.BottomLayerCartan
