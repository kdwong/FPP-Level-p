import ClassicalFPP.SelectedHermitianDuality
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCRightInductionInverseFilteredCounit
import AlgebraicFPP.HCConnectedBottomLayerFormNormalization

noncomputable section

set_option maxHeartbeats 1050000

open CategoryTheory Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "γP" => P.pairCoordinatesConjugation C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint
local notation "Dₐ" => restrictedHermitianDualFunctor γP C.ambientPoints P.preservesBracket

/-- For the prescribed constituent, restricted Hermitian duality passes from
ambient cohomological induction to induction of the dual Levi module. -/
theorem prescribedHermitianDual_isPairSubquotient_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (S : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hq : letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient)))) :
    Representations.IsSubquotient ((Dₐ).obj (op (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)))
      (Q.rightCohomologicalInduction Q.degree
        (restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket)) := by
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let e : (T).V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv e.symm
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  have hocc' := C.exists_compactLiftHom_of_occurs δ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) hocc
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints d δ _ hδ
  have hdetLine := Q.compactOppositeDeterminantScalarEquiv_nonempty C.ambientPoints C.leviPoints
  obtain ⟨φ⟩ := hdetLine
  let ε := Q.compactLeviOppositeDualDeterminant C.ambientPoints C.leviPoints φ
  have hcompactMiddle := Q.exists_bernsteinZuckermanMiddle_compactCoefficientNatIso
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
  obtain ⟨E₀, hE₀⟩ := hcompactMiddle
  have hambientMiddle := Q.exists_bernsteinZuckermanMiddle_ambientNatIso
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq ε
  obtain ⟨E, hE⟩ := hambientMiddle
  let I := Q.oppositeInducedPair (Q.normalizedLevi Z)
  let a := E.hom.app I ≫
    (zuckermanDerived P.preservesBracket Q.ambient_preservesBracket
      Q.restriction.toCoalgHom.toLinearMap Q.degree).map (Q.normalizedOppositeToCoinduced Z)
  have hmap := Q.compactComparison_leftBottomLayer_map
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z φ E₀ hE₀ E hE
  let F := (linearCoyoneda ℂ _).obj (op (T))
  haveI : IsIso (F.map ((R).map a)) := (Q.comparison_compactHom_maps_isIso
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z C param hχ τ ξ hτ hτocc
    (T) (P.compactTypePairLift_irreducible C.ambientPoints δ) v hv hcart hpos ε E₀ a hmap).2
  have ha := (ModuleCat.epi_iff_surjective (F.map ((R).map a))).mp inferInstance
  have hW := isPairSubquotient_of_compactHom_surjective P.k.incl
    (P.compactLiePair_inclusion C.ambientPoints) (P.compactLiePair_adjoint C.ambientPoints)
    (T) a S.inclusion S.quotient S.injective hX hocc' ha
    (C.compactLift_postcompose_bijective δ S.quotient hq).surjective
  let l := CompactHecke.localUnit Eₐ.summand Eₐ.internal (Singleton.singleton Eₐ.trivial)
  have hd := restrictedHermitianDual_isPairSubquotient γP C.ambientPoints P.preservesBracket l
    (CompactHecke.integralAtTrivial_left Eₐ.summand Eₐ.internal Eₐ.trivial Eₐ.trivial_eq)
    (CompactHecke.integralAtTrivial_one Eₐ.summand Eₐ.internal Eₐ.trivial Eₐ.trivial_eq) hW
  have hchosenNormalizedIso := Q.exists_normalizedLeftDerivedHermitianDualIso C.realAdjoint
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Q.degree Z
  obtain ⟨J⟩ := hchosenNormalizedIso
  obtain ⟨N, i, q, hi, hq'⟩ := hd
  exact ⟨N, i ≫ J.hom, q, (injective_of_mono J.hom).comp hi, hq'⟩

/-- A Hermitian admissible module and its restricted Hermitian dual have the
same subquotient realizations. -/
theorem isPairSubquotient_of_hermitianDual_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : ABPTV.IsHermitian (P := P) ρX X) (Eₐ : FiniteCoalgebraDecomposition A)
    {Y : Representations.{u} P.pairCoordinates}
    (h : Representations.IsSubquotient ((Dₐ).obj (op (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X))) Y) :
    Representations.IsSubquotient (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Y := by
  letI := Eₐ.decidable
  obtain ⟨b, hb⟩ := hX
  let H := b.toPairForm_of_connected X C.realAdjoint C.ambientPoints C.ambientConnected
  let l := CompactHecke.localUnit Eₐ.summand Eₐ.internal (Singleton.singleton Eₐ.trivial)
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ A U) :
      letI := c; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ A U X.obj.V) :=
    RationalComodule.finite_hom_finite_source (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction (ABPTV.admissible (P := P) ρX X) U c
  let e := Representations.InvariantHermitianForm.dualIso_of_finiteMultiplicity
    (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) γP C.ambientPoints P.preservesBracket Eₐ.summand Eₐ.internal Eₐ.finite
    Eₐ.trivial Eₐ.trivial_eq H hb hfin
  obtain ⟨N, i, q, hi, hq⟩ := h
  exact ⟨N, i, q ≫ e.inv, hi, (surjective_of_epi e.inv).comp hq⟩

/-- A selected Hermitian constituent forces the prescribed compact Levi
type to occur also in the dual inducing module. -/
theorem occurs_restrictedHermitianDual_of_prescribed_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : ABPTV.IsHermitian (P := P) ρX X) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (Eₐ : FiniteCoalgebraDecomposition A)
    (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift)) («hλ» : C.IsLeviLambdaA ξ «λ»)
    (hd : Representations.IsSubquotient ((Dₐ).obj (op (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)))
      (Q.rightCohomologicalInduction Q.degree
        (restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket))) :
    τ.Occurs (restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket).coaction := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  letI := δ.action
  letI := τ.action
  let Z' := restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket
  let I := Q.rightCohomologicalInduction Q.degree Z'
  letI := Z'.coaction
  letI := I.coaction
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  have hdualSubquotient := C.isPairSubquotient_of_hermitianDual_hc X hX Eₐ hd
  obtain ⟨N, i, q, hi, hq⟩ := hdualSubquotient
  letI := N.coaction
  obtain ⟨j, hj⟩ := hocc
  let qi := toComoduleHom (morphism_intertwines q)
  let ii := toComoduleHom (morphism_intertwines i)
  obtain ⟨k, hk⟩ := postcompose_surjective C.ambient_isLinearlyReductive qi hq j
  have hj' : ii.comp k ≠ 0 := by
    intro h
    have hk₀ : k = 0 := postcompose_injective (U := Fin δ.dim → ℂ) ii hi
      (h.trans (postcompose (U := Fin δ.dim → ℂ) ii).map_zero.symm)
    apply hj
    rw [← hk, hk₀, map_zero]
    rfl
  let j' := (C.compactLiftHomEquiv δ I).symm (ii.comp k)
  have hj'₀ : j' ≠ 0 := fun hz ↦ hj' (by
    simpa [j'] using congrArg (C.compactLiftHomEquiv δ I) hz)
  let e : (T).V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv e.symm
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints d δ _ hδ
  have hchosenInducingIso := C.exists_rightCohomologicalInduction_inducingMultiplicityEquiv_of_grading
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z' τ ξ hτ
    (C.normalizedHermitianDual_grading_of_leviLambdaA Z param hχ τ ξ «λ» hτ hτocc «hλ»)
    (T) (P.compactTypePairLift_irreducible C.ambientPoints δ) v hv hcart hpos
  obtain ⟨F⟩ := hchosenInducingIso
  refine ⟨F j', fun hz ↦ hj'₀ (F.injective ?_)⟩
  rw [map_zero]
  exact Hom.ext fun x ↦ LinearMap.congr_fun hz x

/-- The inverse comparison in the prescribed multiplicity suffices for
Hermiticity reflection. Its application requires only the recovered module,
its irreducibility, and occurrence of the prescribed compact Levi type. -/
theorem exists_prescribedLeviForm_of_hermitian_of_positiveDegree_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (S : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (hZ : Z.IsIrreducible) (hHC : Z.IsHarishChandra)
    (τ : LeviCompactType B) (ξ «λ» : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift)) («hλ» : C.IsLeviLambdaA ξ «λ»)
    (hq : letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient))))
    (hUnique : ∀ L : Representations.{u} Q.leviPair, L.IsIrreducible →
      Representations.IsSubquotient L
        (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) Q.noncompactRadicalDegree) →
      τ.Occurs L.coaction → Nonempty (Z ≅ L))
    (μ lambdaA : C.Weight) (hshift : μ = ξ + C.noncompactShift)
    (hlambda : C.IsLambdaA μ lambdaA) (hcontains : C.ContainsLambdaAParabolic lambdaA)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hH : ABPTV.IsHermitian (P := P) ρX X) :
    ∃ b : Z.InvariantHermitianForm γL, b.toForm.Nondegenerate := by
  letI := Eₗ.decidable
  let Z' := restrictedHermitianDual Z γL C.leviPoints Q.levi_preservesBracket
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal (Singleton.singleton Eₗ.trivial)
  have hfin (U : Type u) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      (c : TauCeti.Comodule ℂ B U) :
      letI := c; letI := Z.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B U Z.V) :=
    Z.finite_compactHom hHC U c
  have hirr : Z'.IsIrreducible :=
    restrictedHermitianDual_isIrreducible_of_finiteMultiplicity γL C.leviPoints Q.levi_preservesBracket
      Eₗ.summand Eₗ.internal Eₗ.finite Eₗ.trivial Eₗ.trivial_eq Z hZ hfin
  have hd := C.prescribedHermitianDual_isPairSubquotient_hc δ X hX hocc Z S Eₐ Eₗ
    param hχ τ ξ hτ hτocc hδ hq
  have hτ' := C.occurs_restrictedHermitianDual_of_prescribed_hc δ X hH hocc Z Eₐ Eₗ
    param hχ τ ξ «λ» hτ hτocc hδ «hλ» hd
  have hsub := C.isPairSubquotient_of_hermitianDual_hc X hH Eₐ hd
  obtain ⟨S', i, p, hi, hp⟩ := hsub
  obtain ⟨ψ, hψ⟩ := C.exists_infinitesimalCharacter_of_leviIrreducible Z' hirr
  obtain ⟨lam, hlam⟩ := Q.exists_leviInfinitesimalParameter Z' ψ hψ
  have hfin' : letI := τ.action; letI := Z'.coaction
      Module.Finite ℂ (TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) Z'.V) := by
    let e : ULift.{u} (Fin τ.dim → ℂ) ≃ₗ[ℂ] (Fin τ.dim → ℂ) := ULift.moduleEquiv
    letI := τ.action
    letI := Z'.coaction
    letI := transport τ.action e
    letI := restrictedHermitianDual_finiteMultiplicity γL C.leviPoints Q.levi_preservesBracket
      Eₗ.summand Eₗ.internal Eₗ.finite Eₗ.trivial Eₗ.trivial_eq Z hfin _ (transport τ.action e)
    exact Module.Finite.equiv (compactCoordinateHomEquiv τ.action Z'.coaction)
  have hrec := C.inducing_subquotient_of_selectedNilradical_hc X μ lambdaA δ
    (hshift.symm ▸ hδ) hocc hlambda hcontains Z' hirr ⟨S', i, p, hi, hp⟩ lam hlam
    τ ξ hτ hτ' hshift hfin' k hk
  obtain ⟨e⟩ := hUnique Z' hirr hrec hτ'
  exact exists_invariantHermitianForm_of_dualIso Z γL C.leviPoints Q.levi_preservesBracket hZ e

end ClassicalFPP.BottomLayerCartan
