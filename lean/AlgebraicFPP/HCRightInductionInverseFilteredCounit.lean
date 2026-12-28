import ClassicalFPP.RightInductionInverseFilteredCounit
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedCompactTypeHom
import AlgebraicFPP.HCSelectedBottomLayerBoundaryGrading

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["rightInduction_nilradicalSubquotient_of_lower_degree_exclusion",
    "rightInduction_nilradicalSubquotient_of_lower_degree_cost",
    "rightInduction_nilradicalSubquotient_of_inductionGrading",
    "inducing_subquotient_of_inductionNilradical_hc",
    "inducing_subquotient_of_restrictedInductionNilradical"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1050000

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ZeroObject

namespace ClassicalFPP.BottomLayerCartan

open private transverseVolumePair from ClassicalFPP.RightInductionInverseFilteredCounit

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
local notation "Ch" => CochainComplex L ℤ
local notation "HdegZero" => HomologicalComplex.homologyFunctor L (ComplexShape.up ℤ) (0 : ℤ)
local notation:max "I" Z:arg => Q.rightCohomologicalInduction Q.degree Z
local notation "R" => Q.noncompactRadicalDegree

section ActualResolution

local notation "hB" => C.leviPoints
local notation "s" => ComplexShape.up ℕ

variable (Z : Representations.{u} Q.leviPair) (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l)
  (h₁ : l (1 : B) = 1) (J : CategoryTheory.InjectiveResolution (Q.normalizedParabolic Z))

local notation "U" => (Q.parabolicZuckermanCoinduction.mapHomologicalComplex (s)).obj J.cocomplex
local notation "Gtotal" => Q.resolvingNilradicalTotalFunctor hB
local notation "εtotal" => Q.parabolicNilradicalTotalCounit hB J.cocomplex
local notation:max "cap" n:arg => resolvingUpperTruncationInclusion (U) n
local notation "Nᵤ" => P.k.comap Q.u.incl
local notation "Lᵤ" => ⋀[ℂ]^R (Q.u ⧸ (Nᵤ).toSubmodule)

/-- An irreducible inducing module is detected in the nilradical cohomology
of its right induction using the prescribed shifted compact occurrence. -/
theorem inducing_subquotient_of_inductionNilradical_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ lambdaA : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (Z₀ : L) (hZ : Z₀.IsIrreducible) (S : ABPTV.BottomLayerSubquotient Q Z₀ X)
    (lam : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z₀.coaction) (hshift : μ = ξ + C.noncompactShift)
    (k : ℕ) (hk : k + 1 = Q.degree) :
    Representations.IsSubquotient Z₀
      (Q.nilradicalCohomology hB (I Z₀) R) := by
  let hC := C.ambientPoints
  letI : EnoughInjectives (Representations.{u} Q.parabolicPair) :=
    enoughInjectives Q.parabolic_preservesBracket
  let J₀ := CategoryTheory.InjectiveResolution.of (Q.normalizedParabolic Z₀)
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition hB C.levi_isLinearlyReductive
  letI := E.decidable
  let l₀ := CompactHecke.localUnit E.summand E.internal {E.trivial}
  have hl₀ := CompactHecke.integralAtTrivial_left E.summand E.internal E.trivial E.trivial_eq
  have h₀ := CompactHecke.integralAtTrivial_one E.summand E.internal E.trivial E.trivial_eq
  let n := k + 1
  let U₀ := (Q.parabolicZuckermanCoinduction.mapHomologicalComplex (s)).obj J₀.cocomplex
  let W := resolvingUpperTruncation U₀ n
  let a := resolvingUpperTruncationInclusion U₀ n
  let Res := restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC)
  let T := P.compactTypePairLift hC δ
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC)
    C.ambient_isLinearlyReductive T
  obtain ⟨g, hg⟩ := C.exists_selectedCompactTypeHom_hc Z₀ S δ hd
  letI : QuasiIsoAt a n :=
    U₀.quasiIsoAt_ιTruncLE (initialCochainEmbedding n) (j := ⟨n, le_rfl⟩) rfl
  let e : (I Z₀) ≅ W.homology n :=
    eqToIso (congrArg (fun p ↦ Q.rightCohomologicalInduction p Z₀) hk.symm) ≪≫
      Q.rightInductionIso_resolvingCohomology hB Z₀ l₀ hl₀ h₀ J₀ n ≪≫
      (asIso (HomologicalComplex.homologyMap a n)).symm
  let π := Res.map (W.homologyπ n)
  haveI : Epi π := epi_of_surjective π (surjective_of_epi (W.homologyπ n))
  obtain ⟨b, hb⟩ := Projective.factors (g ≫ (Res.mapIso e).hom) π
  have hbn : b ≫ π ≠ 0 := by
    rw [hb]
    exact fun hz ↦ hg ((cancel_mono (Res.mapIso e).hom).mp (hz.trans CategoryTheory.Limits.zero_comp.symm))
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest hC D δ μ hδ
  let s₀ := ξ C.compactGrading + Q.determinantTrace Q.gradingInLevi
  have hs₀ := C.normalizedLevi_grading_of_occurring_highestWeight Z₀ lam hparam
    τ ξ hτ hτocc
  have hbnd : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s₀.re := by
    rw [hshift]
    dsimp only [s₀]
    rw [C.determinantTrace_eq_compactRadicalTrace_add_noncompactShift]
    simp only [LinearMap.add_apply, Complex.add_re]
    linarith
  obtain ⟨t, φ, hφ⟩ := transverseVolumePair (Q := Q)
  have hnz := C.rightInduction_prescribedTruncatedCounit_nonzero T l₀ hl₀ h₀ Z₀ J₀
    k hk s₀ hs₀ (P.compactTypePairLift_irreducible hC δ) μ v hv hcart hpos hbnd b hbn φ t hφ
  exact C.rightInduction_nilradicalSubquotient_of_inductionGrading Z₀ l₀ hl₀ h₀ J₀
    hZ τ ξ μ lambdaA hτocc hτ
    hshift «hλ» hq lam hparam k hk hnz

/-- A corresponding Levi datum is detected in the nilradical cohomology of
its actual right cohomologically induced module. -/
theorem correspondingInducing_subquotient_of_inductionNilradical_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ lambdaA : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (Z' : ABPTV.CorrespondingLeviDatum C X μ lambdaA)
    (k : ℕ) (hk : k + 1 = Q.degree) :
    Representations.IsSubquotient Z'.inducing
      (Q.nilradicalCohomology hB (I Z'.inducing) R) :=
  C.inducing_subquotient_of_inductionNilradical_hc X μ lambdaA δ hδ hd «hλ» hq
    Z'.inducing Z'.irreducible Z'.realization Z'.parameter Z'.character Z'.lowestType Z'.lowestWeight
    Z'.lowest.2.1 Z'.lowest.1 Z'.weight_shift k hk


theorem correspondingInducing_subquotient_of_inductionNilradical_of_cost_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ lambdaA : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (Z' : ABPTV.CorrespondingLeviDatum C X μ lambdaA)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hcost : ∀ p, p ≤ k → ∀ (σ : CompactType A₀) η,
      σ.Occurs (Q.rightCohomologicalInduction p Z'.inducing).coaction →
      D.IsHighestWeight σ η → D.cost μ ≤ D.cost η) :
    Representations.IsSubquotient Z'.inducing
      (Q.nilradicalCohomology hB (I Z'.inducing) R) := by
  exact C.correspondingInducing_subquotient_of_inductionNilradical_hc
    X μ lambdaA δ hδ hd «hλ» hq Z' k hk

/-- In the actual induced module, the prescribed nilradical cohomology
retains the entire shifted compact multiplicity of a corresponding datum. -/
theorem inducing_full_cohomologyMultiplicity_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z₀ : L) (hZ : Z₀.IsIrreducible) (S₀ : ABPTV.BottomLayerSubquotient Q Z₀ X)
    (lam : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z₀.coaction) (hshift : μ = ξ + C.noncompactShift)
    (hfiniteZ : letI := τ.action; letI := Z₀.coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z₀.V))
    (k : ℕ) (hk : k + 1 = Q.degree) :
    let M := I Z₀
    let H := Q.nilradicalCohomology C.leviPoints M R
    letI := δ.action
    letI := τ.action
    letI := M.coaction
    letI := H.coaction
    letI := Z₀.coaction
    Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) M.V) ∧
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) ∧
      Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) M.V) =
        Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) ∧
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) =
        Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z₀.V) := by
  let M := I Z₀
  let H := Q.nilradicalCohomology C.leviPoints M R
  letI := δ.action
  letI := τ.action
  letI := M.coaction
  letI := H.coaction
  letI := Z₀.coaction
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z₀.V) :=
    hfiniteZ
  obtain ⟨Eₐ⟩ := nonempty_finiteCoalgebraDecomposition C.ambientPoints C.ambient_isLinearlyReductive
  obtain ⟨Eₗ⟩ := nonempty_finiteCoalgebraDecomposition C.leviPoints C.levi_isLinearlyReductive
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  have hequiv₀ := C.exists_ambientMultiplicityEquiv_leviMultiplicity
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z₀ lam hparam
    δ τ ξ (hshift ▸ hδ) hτ hτocc
  obtain ⟨e⟩ := hequiv₀
  letI hfinite : Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) M.V) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  have hquot₀ := C.prescribedLeviCohomologyMultiplicity_subquotient_of_pairGradingBound M
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive δ μ «λ»
    (C.rightInduction_occurring_grading_ge Z₀ lam hparam
      τ ξ μ hτ hτocc hshift Q.degree)
    hδ «hλ» hq τ ξ hτ hshift
  obtain ⟨W, q, hq'⟩ := hquot₀
  letI : AddCommGroup (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) M.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ W := FiniteDimensional.of_injective W.subtype W.subtype_injective
  letI hfiniteH : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) :=
    Module.Finite.of_surjective q hq'
  have hUpper := (LinearMap.finrank_le_finrank_of_surjective hq').trans
    (Submodule.finrank_le W)
  have hsource₀ :=
    C.inducing_subquotient_of_inductionNilradical_hc X μ «λ» δ hδ hd «hλ» hq
      Z₀ hZ S₀ lam hparam τ ξ hτ hτocc hshift k hk
  obtain ⟨S, j, p, hj, hp⟩ := hsource₀
  letI := S.coaction
  let j₀ := postcompose («U» := Fin τ.dim → ℂ) (toComoduleHom (morphism_intertwines j))
  let p₀ := postcompose («U» := Fin τ.dim → ℂ) (toComoduleHom (morphism_intertwines p))
  have hj₀ : Function.Injective j₀ := postcompose_injective _ hj
  have hp₀ : Function.Surjective p₀ := postcompose_surjective C.levi_isLinearlyReductive _ hp
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) H.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup (Hom ℂ B (Fin τ.dim → ℂ) S.V) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) S.V) :=
    FiniteDimensional.of_injective j₀ hj₀
  have hLower := (LinearMap.finrank_le_finrank_of_surjective hp₀).trans
    (LinearMap.finrank_le_finrank_of_injective hj₀)
  have hEq : Module.finrank ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) M.V) =
      Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) H.V) := by
    exact le_antisymm (e.finrank_eq.le.trans hLower) hUpper
  exact ⟨hfinite, hfiniteH, hEq, hEq.symm.trans e.finrank_eq⟩


/-- An irreducible inducing module is recovered in the actual
nilradical cohomology of the selected constituent. -/
theorem inducing_subquotient_of_selectedNilradical_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z₀ : L) (hZ : Z₀.IsIrreducible) (S : ABPTV.BottomLayerSubquotient Q Z₀ X)
    (lam : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z₀.coaction) (hshift : μ = ξ + C.noncompactShift)
    (hfinite : letI := τ.action; letI := Z₀.coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z₀.V))
    (k : ℕ) (hk : k + 1 = Q.degree) :
    Representations.IsSubquotient Z₀
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R) := by
  have hI := C.rightInduction_occurring_grading_ge Z₀ lam hparam
    τ ξ μ hτ hτocc hshift Q.degree
  have hsub := C.inducing_subquotient_of_inductionNilradical_hc
    X μ «λ» δ hδ hd «hλ» hq Z₀ hZ S lam hparam τ ξ hτ hτocc hshift k hk
  have hfull₀ :=
    C.inducing_full_cohomologyMultiplicity_hc X μ «λ» δ hδ hd «hλ» hq
      Z₀ hZ S lam hparam τ ξ hτ hτocc hshift hfinite k hk
  obtain ⟨_, hfin, _, hfull⟩ := hfull₀
  letI := τ.action
  letI := Z₀.coaction
  have hcoh :
      let Y := Q.nilradicalCohomology C.leviPoints (I Z₀) (0 + R)
      letI := Y.coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) Y.V) ∧
        Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Y.V) =
          Module.finrank ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z₀.V) := by
    rw [Nat.zero_add]
    exact ⟨hfin, hfull⟩
  simpa only [Nat.zero_add] using
    C.selected_nilradicalSubquotient_transfer_of_full_inducedCohomology
      S.inclusion S.quotient S.injective S.surjective
      δ μ «λ» hδ hd «hλ» hq τ ξ hτ hshift hI
      Z₀ hZ hτocc (by simpa only [Nat.zero_add] using hsub)
      hcoh.1 hcoh.2


/-- A corresponding inducing module is recovered in the actual
nilradical cohomology of the selected constituent. -/
theorem correspondingInducing_subquotient_of_selectedNilradical_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z : ABPTV.CorrespondingLeviDatum C X μ «λ») (k : ℕ) (hk : k + 1 = Q.degree) :
    Representations.IsSubquotient Z.inducing
      (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R) :=
  C.inducing_subquotient_of_selectedNilradical_hc X μ «λ» δ hδ hd «hλ» hq
    Z.inducing Z.irreducible Z.realization Z.parameter Z.character Z.lowestType Z.lowestWeight
    Z.lowest.2.1 Z.lowest.1 Z.weight_shift ((Z.inducing.admissible Z.harishChandra) _ _ Z.lowestType.simple) k hk


/-- A corresponding inducing module is recovered in the selected
constituent whenever the realization retains the prescribed multiplicity
under its inclusion and quotient. -/
theorem correspondingInducing_subquotient_of_fullPrescribedMultiplicity_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z : ABPTV.CorrespondingLeviDatum C X μ «λ») (k : ℕ) (hk : k + 1 = Q.degree)
    (hm : letI := δ.action
      letI := Z.realization.source.coaction
      letI := (I Z.inducing).coaction
      letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Surjective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines Z.realization.inclusion))) ∧
      Function.Injective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines Z.realization.quotient)))) :
    Representations.IsSubquotient Z.inducing (Q.nilradicalCohomology C.leviPoints (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X) R) := by
  exact C.selected_nilradicalSubquotient_transfer_of_inductionGrading_hc Z.inducing Z.irreducible
    Z.realization δ μ «λ» hδ «hλ» hq Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.lowest.1
    Z.weight_shift Z.parameter Z.character hm
    (C.correspondingInducing_subquotient_of_inductionNilradical_hc X μ «λ» δ hδ hd «hλ» hq Z k hk)

end ActualResolution

end ClassicalFPP.BottomLayerCartan
