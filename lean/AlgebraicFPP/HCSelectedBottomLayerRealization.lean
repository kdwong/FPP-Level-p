import ClassicalFPP.InvariantMultiplicitySubquotient
import ClassicalFPP.PrescribedAmbientMultiplicity
import ClassicalFPP.PrescribedNilradicalInvariantMultiplicity
import ClassicalFPP.RightInductionRationalInvariantMultiplicity
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCPrescribedNilradicalInvariantMultiplicity

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory TauCeti.Comodule ClassicalFPP.Representations ClassicalFPP.RationalComodule
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (X : Langlands.HarishChandra.HC.{u} ρX.pair)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "H" => Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree
local notation "K" => fixedEnvelopingSubalgebra P.adjoint P.preservesBracket

/-- The prescribed multiplicity in a Levi subquotient of nilradical
cohomology equals the ambient lowest multiplicity with its projected
invariant operator action. The comparison also retains the full Levi
invariant action on passage from the cohomology to that subquotient. -/
theorem exists_prescribedLeviMultiplicityEquiv_of_nilradicalSubquotient_hc
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (Eₐ : FiniteCoalgebraDecomposition A)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (Z : Representations.{u} Q.leviPair) (hsub : Representations.IsSubquotient Z (H))
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (hocc : τ.Occurs Z.coaction) :
    letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
    letI := τ.action; letI := (H).coaction; letI := Z.coaction
    ∃ e : Hom ℂ A (Fin δ.dim → ℂ) X.obj.V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) (H).V,
      ∃ F : Hom ℂ B (Fin τ.dim → ℂ) (H).V ≃ₗ[ℂ] Hom ℂ B (Fin τ.dim → ℂ) Z.V,
        (∀ a f, e (fixedEnveloping_compactHomEnd δ.action P.preservesBracket
          C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f) =
          fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints (H)
            (Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc a) (e f)) ∧
        (∀ b f, F (fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints (H) b f) =
          fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints Z b (F f)) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := τ.action
  letI := Z.coaction
  letI := (H).coaction
  let projection := Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc
  have hoccH : τ.Occurs (H).coaction := by
    obtain ⟨W, i, q, hi, hq⟩ := hsub
    letI := W.coaction
    obtain ⟨j, hj⟩ := hocc
    have hfiniteLiftData := postcompose_surjective hredB (toComoduleHom (morphism_intertwines q)) hq j
    obtain ⟨f, hf⟩ := hfiniteLiftData
    let inc := toComoduleHom (morphism_intertwines i)
    refine ⟨inc.comp f, ?_⟩
    intro hz
    have hf₀ : f = 0 := (postcompose_injective inc hi) (by
      change inc.comp f = postcompose inc 0
      rw [map_zero]
      exact Hom.ext fun u ↦ LinearMap.congr_fun hz u)
    exact hj (congrArg Hom.toLinearMap (hf.symm.trans (by rw [hf₀, map_zero])))
  have hequivLeviData := C.exists_prescribedNilradicalMultiplicityEquiv_fixedEnveloping_hc
    X Eₐ hredA hredB hc hX δ μ lambdaA hlow hδ «hλ» hcontains τ ξ hτ hshift hoccH
  obtain ⟨e, he⟩ := hequivLeviData
  have hfin := (ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple
  have hsubquotientData := fullInvariantMultiplicityEquiv_of_pairSubquotient
    δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
    τ.action Q.levi_preservesBracket C.leviPoints Eₐ C.ambientConnected hX hfin δ.simple.2
    hredB projection e he hsub
    (by obtain ⟨f, hf⟩ := hocc; exact ⟨f, fun hz ↦ hf (congrArg Hom.toLinearMap hz)⟩)
  obtain ⟨F, hF⟩ := hsubquotientData
  exact ⟨e, F, he, hF⟩

/-- In normalized right induction of the prescribed Levi subquotient,
the irreducible ambient subquotient containing the prescribed type exists
and is unique up to isomorphism. The prescribed irreducible Levi
subquotient is also unique among the irreducible subquotients of
nilradical cohomology containing the prescribed Levi type. Every
realization retains the full compact multiplicity of the prescribed type
under the inclusion and quotient maps. -/
theorem selectedBottomLayer_exists_unique_of_prescribedLeviSubquotient_hc
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (hc : ∀ e : B, e * e = e → e = 0 ∨ e = 1)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (δ : CompactType A₀) (μ lambdaA : C.Weight)
    (hlow : D.IsLowest (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction δ) (hδ : D.IsHighestWeight δ μ)
    («hλ» : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (Z : Representations.{u} Q.leviPair) (param : Module.Dual ℂ Q.C.h)
    (hχ : Q.HasLeviInfinitesimalCharacter Z param) (hZ : Z.IsIrreducible)
    (hsub : Representations.IsSubquotient Z (H))
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) (hocc : τ.Occurs Z.coaction) :
    Nonempty (ABPTV.BottomLayerSubquotient Q Z X) ∧
      (∀ Y : Representations.{u} P.pairCoordinates, Y.IsIrreducible →
        Representations.IsSubquotient Y (Q.rightCohomologicalInduction Q.degree Z) →
        δ.Occurs Y.coaction → Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y)) ∧
      (∀ L : Representations.{u} Q.leviPair, L.IsIrreducible →
        Representations.IsSubquotient L (H) → τ.Occurs L.coaction → Nonempty (Z ≅ L)) ∧
      ∀ S : ABPTV.BottomLayerSubquotient Q Z X,
        letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
        letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
        Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
          (toComoduleHom (morphism_intertwines S.inclusion))) ∧
        Function.Bijective (postcompose (U := Fin δ.dim → ℂ)
          (toComoduleHom (morphism_intertwines S.quotient))) := by
  letI : FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ A) :=
    Module.Finite.of_injective P.inclusion.toLinearMap P.injective_inclusion
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := τ.action
  letI := Z.coaction
  letI := (H).coaction
  let I := Q.rightCohomologicalInduction Q.degree Z
  letI := I.coaction
  let projection := Q.cohomologicalFixedEnvelopingProjection C.ambientPoints C.leviPoints hc
  let actA := fun Y a ↦ fixedEnveloping_compactHomEnd δ.action P.preservesBracket C.ambientPoints Y a
  let actL := fun Y a ↦ fixedEnveloping_compactHomEnd τ.action Q.levi_preservesBracket C.leviPoints Y a
  have hfin := (ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple
  have hequivPrescribedData := C.exists_prescribedLeviMultiplicityEquiv_of_nilradicalSubquotient_hc
    X Eₐ hredA hredB hc hX δ μ lambdaA hlow hδ «hλ» hcontains Z hsub τ ξ hτ hshift hocc
  obtain ⟨e, F, he, hF⟩ := hequivPrescribedData
  let eL := e.trans F
  have heL (a : K) (f : Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) :
      eL (actA (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f) = actL Z (projection a) (eL f) := by
    change F (e (actA (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f)) = actL Z (projection a) (F (e f))
    rw [he, hF]
  have hδ' : D.IsHighestWeight δ (ξ + C.noncompactShift) := hshift ▸ hδ
  have hequivAmbientData := C.exists_ambientMultiplicityEquiv_leviMultiplicity_fixedEnveloping
    hc Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z param hχ δ τ ξ hδ' hτ hocc
  obtain ⟨eI, heI⟩ := hequivAmbientData
  let eA := eL.trans eI.symm
  have heA (a : K) (f : Hom ℂ A (Fin δ.dim → ℂ) X.obj.V) :
      eA (actA (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f) = actA I a (eA f) := by
    apply eI.injective
    change eI (eI.symm (eL (actA (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) a f))) =
      eI (actA I a (eI.symm (eL f)))
    rw [heI, eI.apply_symm_apply, eI.apply_symm_apply, heL]
  have unique (Y : Representations.{u} P.pairCoordinates) (hY : Y.IsIrreducible)
      (hYsub : Representations.IsSubquotient Y I) (hYocc : δ.Occurs Y.coaction) :
      Nonempty ((ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) ≅ Y) := by
    letI := Y.coaction
    obtain ⟨f, hf⟩ := hYocc
    have hf₀ : f ≠ 0 := fun hz ↦ hf (congrArg Hom.toLinearMap hz)
    have hequivIntermediateData := invariantMultiplicityEquiv_of_pairSubquotient
      δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      δ.action P.preservesBracket C.ambientPoints Eₐ C.ambientConnected hX hfin δ.simple.2
      hredA id eA heA hYsub ⟨f, hf₀⟩
    obtain ⟨eY, heY⟩ := hequivIntermediateData
    obtain ⟨g, hg⟩ := eY.surjective f
    exact nonempty_iso_of_invariantMultiplicityMap δ.action P.preservesBracket C.ambientPoints
      Eₐ C.ambientConnected hX hY eY.toLinearMap ⟨g, hg.symm ▸ hf₀⟩ heY
  refine ⟨?_, unique, ?_, ?_⟩
  · obtain ⟨Y, hY, hYsub, hYocc⟩ := C.exists_prescribedAmbientSubquotient
      Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
      Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z param hχ δ τ ξ hδ' hτ hocc
    obtain ⟨iso⟩ := unique Y hY hYsub hYocc
    obtain ⟨N, i, p, hi, hp⟩ := hYsub
    exact ⟨⟨N, i, p ≫ iso.inv, hi, (surjective_of_epi iso.inv).comp hp⟩⟩
  · intro L hL hLsub hLocc
    letI := L.coaction
    obtain ⟨f, hf⟩ := hLocc
    have hf₀ : f ≠ 0 := fun hz ↦ hf (congrArg Hom.toLinearMap hz)
    have hequivChosenData := fullInvariantMultiplicityEquiv_of_pairSubquotient
      δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      τ.action Q.levi_preservesBracket C.leviPoints Eₐ C.ambientConnected hX hfin δ.simple.2
      hredB projection e he hLsub ⟨f, hf₀⟩
    obtain ⟨F', hF'⟩ := hequivChosenData
    let G := F.symm.trans F'
    have hG : ∃ g, G.toLinearMap g ≠ 0 := by
      refine ⟨G.symm f, fun h ↦ hf₀ ?_⟩
      change G (G.symm f) = 0 at h
      exact (G.apply_symm_apply f).symm.trans h
    refine nonempty_iso_of_invariantMultiplicityMap τ.action Q.levi_preservesBracket C.leviPoints
      Eₗ hc hZ hL G.toLinearMap hG ?_
    intro b g
    change F' (F.symm (actL Z b g)) = actL L b (F' (F.symm g))
    have hFb : F.symm (actL Z b g) = actL (H) b (F.symm g) := by
      apply F.injective
      rw [F.apply_symm_apply, hF, F.apply_symm_apply]
    rw [hFb, hF']
  · intro S
    letI := S.source.coaction
    obtain ⟨f, hf⟩ := hlow.1
    have hf₀ : f ≠ 0 := fun hz ↦ hf (congrArg Hom.toLinearMap hz)
    exact compactMultiplicityMaps_bijective_of_invariantComparison
      δ.action P.preservesBracket C.ambientPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
      δ.action P.preservesBracket C.ambientPoints Eₐ C.ambientConnected hX hfin δ.simple.2
      hredA id eA heA S.inclusion S.quotient S.injective S.surjective ⟨f, hf₀⟩

end ClassicalFPP.BottomLayerCartan
