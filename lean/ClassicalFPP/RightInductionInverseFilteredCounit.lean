import ClassicalFPP.PrescribedAmbientMultiplicity
import ClassicalFPP.RightInductionLeviCenterRootWord
import ClassicalFPP.SelectedBottomLayerBoundaryGrading
import ClassicalFPP.CompactTypeSubquotientTransfer
import ClassicalFPP.CompactMultiplicityOneQuotients
import ClassicalFPP.RightInductionPrescribedTotalCounit
import ClassicalFPP.CompactTypeTransport
import ClassicalFPP.SelectedNilradicalCycleTransfer

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["rightInduction_nilradicalSubquotient_of_lower_degree_exclusion",
    "rightInduction_nilradicalSubquotient_of_lower_degree_cost",
    "rightInduction_nilradicalSubquotient_of_inductionGrading",
    "inducing_subquotient_of_inductionNilradical",
    "inducing_subquotient_of_restrictedInductionNilradical"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1050000

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits WithConv LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ZeroObject

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀}
  {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P} (C : BottomLayerCartan D Q)

set_option hygiene false in
local notation "L" => GKModule.{u} Q.leviPair
local notation "Ch" => CochainComplex L ℤ
local notation "HdegZero" => HomologicalComplex.homologyFunctor L (ComplexShape.up ℤ) (0 : ℤ)
local notation:max "I" Z:arg => Q.rightCohomologicalInduction Q.degree Z
local notation "R" => Q.noncompactRadicalDegree

include C in
/-- A surjective counit from the middle cohomology gives an irreducible
subquotient of the quotient cohomology if the left cohomology lacks the
specified compact type. -/
theorem nilradicalSubquotient_of_filteredCounit
    {ι : Type*} {shape : ComplexShape ι} (m : ι) (Z W₀ : L) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (hτ : τ.Occurs Z.coaction)
    (S : ShortComplex (HomologicalComplex L shape)) (hS : S.ShortExact)
    (ε : S.X₂.homology m ⟶ Z) (hε : Function.Surjective (linearMap ε))
    (hLower : ¬ τ.Occurs (S.X₁.homology m).coaction)
    (eTop : S.X₃.homology m ≅ W₀) :
    GKModule.IsSubquotient Z W₀ := by
  let H₀ := HomologicalComplex.homologyFunctor L shape m
  letI := τ.action
  let d := (H₀).map S.f
  let p := (H₀).map S.g
  have hex : LinearMap.range (linearMap d) = LinearMap.ker (linearMap p) :=
    (shortComplex_exact_iff_range _).mp (hS.homology_exact₂ m)
  let idm := 𝟙 ((H₀).obj S.X₂)
  let c : (H₀).obj S.X₂ ⟶ (0 : L) := 0
  have hid : LinearMap.range (linearMap idm) = LinearMap.ker (linearMap c) := by
    dsimp only [idm, c]
    rw [linearMap_id, linearMap_zero, LinearMap.range_id, LinearMap.ker_zero]
  have hZsub : GKModule.IsSubquotient Z ((H₀).obj S.X₂) :=
    ⟨(H₀).obj S.X₂, idm, ε, Function.injective_id, hε⟩
  have hT :
      letI := Z.coaction
      ∃ g : Hom ℂ B (Fin τ.dim → ℂ) Z.V, g ≠ 0 := by
    letI := Z.coaction
    obtain ⟨g, hg⟩ := hτ
    exact ⟨g, fun h ↦ hg (congrArg Hom.toLinearMap h)⟩
  have hD :
      letI := ((H₀).obj S.X₁).coaction
      ∀ g : Hom ℂ B (Fin τ.dim → ℂ) ((H₀).obj S.X₁).V, g = 0 := by
    letI := ((H₀).obj S.X₁).coaction
    intro g
    by_contra hg
    exact hLower ⟨g, fun h ↦ hg (Hom.ext fun u ↦ LinearMap.congr_fun h u)⟩
  have hZero :
      letI := (0 : L).coaction
      ∀ g : Hom ℂ B (Fin τ.dim → ℂ) (0 : L).V, g = 0 := by
    letI := (0 : L).coaction
    intro g
    apply Hom.ext
    intro u
    have hid₀ : (𝟙 (0 : L)) = (0 : (0 : L) ⟶ 0) :=
      (isZero_zero L).eq_of_src _ _
    have he := LinearMap.congr_fun (congrArg linearMap hid₀) (g u)
    simpa only [linearMap_id, linearMap_zero, LinearMap.id_apply, LinearMap.zero_apply,
      Hom.zero_apply] using he
  obtain ⟨W, i, q, hi, hq⟩ := hZsub.transfer_of_compactMultiplicity (U := Fin τ.dim → ℂ)
    C.levi_isLinearlyReductive idm p d c hid hex hD hZero hZ hT
  exact ⟨W, i ≫ eTop.hom, q, (injective_of_mono eTop.hom).comp hi, hq⟩

/-- A counit on the cohomology of a filtered complex detects the inducing
module in its quotient complex whenever the prescribed compact Levi type
is absent from the cohomology of the lower subcomplex. -/
theorem rightInduction_nilradicalSubquotient_of_filteredCounit
    (Z : L) (hZ : Z.IsIrreducible)
    (τ : LeviCompactType B) (hτ : τ.Occurs Z.coaction)
    (S : ShortComplex Ch) (hS : S.ShortExact)
    (ε : (HdegZero).obj S.X₂ ⟶ Z) (hε : Function.Surjective (linearMap ε))
    (hLower : ¬ τ.Occurs ((HdegZero).obj S.X₁).coaction)
    (eTop : (HdegZero).obj S.X₃ ≅ Q.nilradicalCohomology C.leviPoints (I Z) R) :
    GKModule.IsSubquotient Z (Q.nilradicalCohomology C.leviPoints (I Z) R) :=
  C.nilradicalSubquotient_of_filteredCounit (0 : ℤ) Z _ hZ τ hτ S hS ε hε hLower eTop

section ActualResolution

local notation "hB" => C.leviPoints
local notation "s" => ComplexShape.up ℕ

variable (Z : GKModule.{u} Q.leviPair) (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l)
  (h₁ : l (1 : B) = 1) (J : CategoryTheory.InjectiveResolution (Q.normalizedParabolic Z))

local notation "U" => (Q.parabolicZuckermanCoinduction.mapHomologicalComplex (s)).obj J.cocomplex
local notation "Gtotal" => Q.resolvingNilradicalTotalFunctor hB
local notation "εtotal" => Q.parabolicNilradicalTotalCounit hB J.cocomplex
local notation:max "cap" n:arg => resolvingUpperTruncationInclusion (U) n
local notation "Nᵤ" => P.k.comap Q.u.incl
local notation "Lᵤ" => ⋀[ℂ]^R (Q.u ⧸ (Nᵤ).toSubmodule)

private theorem totalDegreeOfRadical :
    Q.degree + R = Module.finrank ℂ Q.u := by
  have he := (Nᵤ).toSubmodule.finrank_quotient_add_finrank
  change Module.finrank ℂ (Q.u ⧸ (Nᵤ).toSubmodule) + Module.finrank ℂ Nᵤ =
    Module.finrank ℂ Q.u at he
  rw [Q.transverseRadical_finrank, Q.compactRadical_finrank_eq_degree, add_comm] at he
  exact he

private theorem transverseVolumePair :
    ∃ (t : Lᵤ) (φ : Module.Dual ℂ Lᵤ), φ t = 1 := by
  letI : FiniteDimensional ℂ Lᵤ :=
    Module.Finite.of_basis ((Module.finBasis ℂ (Q.u ⧸ (Nᵤ).toSubmodule)).exteriorPower R)
  have hdim : Module.finrank ℂ Lᵤ = 1 := by
    rw [exteriorPower.finrank_eq, Q.transverseRadical_finrank, Nat.choose_self]
  obtain ⟨t, ht⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (by rw [hdim]; decide : 0 < Module.finrank ℂ Lᵤ)
  exact ⟨t, Module.Projective.exists_dual_eq_one ℂ ht⟩

include hl h₁ in
/-- The actual truncated counit recovers the inducing module once the
prescribed compact type is excluded in the lower resolving degrees. -/
theorem rightInduction_nilradicalSubquotient_of_lower_degree_exclusion
    (hZ : Z.IsIrreducible) (τ : LeviCompactType B) (hτ : τ.Occurs Z.coaction)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hc : HomologicalComplex.homologyMap ((Gtotal).map (cap (k + 1)) ≫ (εtotal)) (k + 1 + R) ≠ 0)
    (hLower : ∀ p, p ≤ k → ¬ τ.Occurs
      (Q.nilradicalCohomology hB ((U).homology p) (k + 1 + R - p)).coaction) :
    GKModule.IsSubquotient Z (Q.nilradicalCohomology hB (I Z) R) := by
  let m := k + 1 + R
  let S := Q.resolvingNilradicalTotalCut hB (U) k
  have hm : m = Module.finrank ℂ Q.u :=
    (congrArg (· + R) hk).trans (totalDegreeOfRadical (Q := Q))
  let c := HomologicalComplex.homologyMap ((Gtotal).map (cap (k + 1)) ≫ (εtotal)) m
  let e : (Q.parabolicNilradicalTargetTotal hB J.cocomplex).homology m ≅ Z :=
    eqToIso (congrArg (fun r ↦ (Q.parabolicNilradicalTargetTotal hB J.cocomplex).homology r) hm) ≪≫
    (Q.normalizedParabolicTopTotalCohomologyIso hB Z J).symm
  let q : S.X₂.homology m ⟶ Z := c ≫ e.hom
  have hq : q ≠ 0 := by
    intro h
    apply hc
    exact (cancel_mono e.hom).mp (h.trans CategoryTheory.Limits.zero_comp.symm)
  have hsurj := GKModule.surjective_of_nonzero_of_irreducible q hZ hq
  have hless : ¬ τ.Occurs (S.X₁.homology m).coaction :=
    Q.resolvingNilradicalTotalUpper_type_absent hB C.levi_isLinearlyReductive τ
      (resolvingUpperTruncation (U) (k + 1)) k m (by dsimp [m]; omega) (fun p hp ↦ by
        let i := cap (k + 1)
        letI : QuasiIsoAt i p := (U).quasiIsoAt_ιTruncLE (initialCochainEmbedding (k + 1))
          (j := ⟨p, Nat.le_succ_of_le hp⟩) rfl
        exact fun ho ↦ hLower p hp
          ((leviType_occurs_pairIso_iff
            (Q.resolvingNilradicalIso_of_pairIso hB (asIso (HomologicalComplex.homologyMap i p))
              (m - p)) τ).mp ho))
  let eI : (I Z) ≅ (U).homology (k + 1) :=
    eqToIso (congrArg (fun n ↦ Q.rightCohomologicalInduction n Z) hk.symm) ≪≫
      Q.rightInductionIso_resolvingCohomology hB Z l hl h₁ J (k + 1)
  let eTop := Q.resolvingNilradicalTotalCut_homologyIso hB (U) k R ≪≫
    Q.resolvingNilradicalIso_of_pairIso hB eI.symm R
  exact C.nilradicalSubquotient_of_filteredCounit m Z _ hZ τ hτ S
    (Q.resolvingNilradicalTotalCut_shortExact hB (U) k) q hsurj hless eTop

include hl h₁ in
/-- The compact cost bound in the lower induction degrees gives the
exclusions required for recovery from the total counit. -/
theorem rightInduction_nilradicalSubquotient_of_lower_degree_cost
    (hZ : Z.IsIrreducible) (τ : LeviCompactType B) (ξ μ lambdaA : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hξ : C.IsLeviHighestWeight τ ξ) (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hc : HomologicalComplex.homologyMap ((Gtotal).map (cap (k + 1)) ≫ (εtotal)) (k + 1 + R) ≠ 0)
    (hcost : ∀ p, p ≤ k → ∀ (σ : CompactType A₀) γ,
      σ.Occurs (Q.rightCohomologicalInduction p Z).coaction →
      D.IsHighestWeight σ γ → D.cost μ ≤ D.cost γ) :
    GKModule.IsSubquotient Z (Q.nilradicalCohomology hB (I Z) R) := by
  apply C.rightInduction_nilradicalSubquotient_of_lower_degree_exclusion Z l hl h₁ J hZ τ hτ k hk hc
  intro p hp ho
  let e := Q.rightInductionIso_resolvingCohomology hB Z l hl h₁ J p
  exact C.prescribedLeviCohomology_not_occurs_above_of_pairCostBound
    (Q.rightCohomologicalInduction p Z) C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    μ lambdaA (hcost p hp) «hλ» hq τ ξ hξ hshift (k + 1 + R - p) (by omega)
    ((leviType_occurs_pairIso_iff
      (Q.resolvingNilradicalIso_of_pairIso hB e (k + 1 + R - p)) τ).mpr ho)

/-- Away from the inducing degree the grading is strict. In every nilradical
degree above the transverse dimension the prescribed type is therefore absent. -/
private theorem prescribedType_absent_of_other_induction_degree
    (τ : LeviCompactType B) (ξ μ lambdaA : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hξ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (p n : ℕ) (hp : p ≠ Q.degree) (hn : R < n) :
    ¬ τ.Occurs (Q.nilradicalCohomology hB (Q.rightCohomologicalInduction p Z) n).coaction := by
  refine C.prescribedLeviCohomology_not_occurs_above_of_pairGradingBound
    (Q.rightCohomologicalInduction p Z) C.ambient_isLinearlyReductive C.levi_isLinearlyReductive
    μ lambdaA ?_ «hλ» hq τ ξ hξ hshift n hn
  intro σ η hσ hη
  let T := P.compactTypePairLift C.ambientPoints σ
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv
    (ULift.moduleEquiv : T.V ≃ₗ[ℂ] (Fin σ.dim → ℂ)).symm
  have hlift := C.exists_compactLiftHom_of_occurs σ (Q.rightCohomologicalInduction p Z) hσ
  obtain ⟨f, hf⟩ := hlift
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints D σ η hη
  rw [hshift]
  exact C.rightInduction_leviCenter_grading_strict_of_degree_ne Z param hχ
    τ ξ hξ hτ p hp T (P.compactTypePairLift_irreducible C.ambientPoints σ)
    η v hv hcart hpos f hf

include hl h₁ in
/-- The actual lower induction degrees have strict grading above the
prescribed highest weight. Their nilradical cohomology cannot obstruct
recovery from the nonzero total counit. -/
theorem rightInduction_nilradicalSubquotient_of_inductionGrading
    (hZ : Z.IsIrreducible) (τ : LeviCompactType B) (ξ μ lambdaA : C.Weight)
    (hτ : τ.Occurs Z.coaction) (hξ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hc : HomologicalComplex.homologyMap ((Gtotal).map (cap (k + 1)) ≫ (εtotal)) (k + 1 + R) ≠ 0) :
    GKModule.IsSubquotient Z (Q.nilradicalCohomology hB (I Z) R) := by
  apply C.rightInduction_nilradicalSubquotient_of_lower_degree_exclusion Z l hl h₁ J hZ τ hτ k hk hc
  intro p hp ho
  let e := Q.rightInductionIso_resolvingCohomology hB Z l hl h₁ J p
  exact C.prescribedType_absent_of_other_induction_degree Z τ ξ μ lambdaA hτ hξ
    hshift «hλ» hq param hχ p (k + 1 + R - p) (by omega) (by omega)
    ((leviType_occurs_pairIso_iff
      (Q.resolvingNilradicalIso_of_pairIso hB e (k + 1 + R - p)) τ).mpr ho)

/-- An irreducible inducing module is detected in the nilradical cohomology
of its right induction using the prescribed shifted compact occurrence. -/
theorem inducing_subquotient_of_inductionNilradical
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ lambdaA : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (Z₀ : L) (hZ : Z₀.IsIrreducible) (S : BottomLayerSubquotient Q Z₀ X)
    (lam : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z₀.coaction) (hshift : μ = ξ + C.noncompactShift)
    (k : ℕ) (hk : k + 1 = Q.degree) :
    GKModule.IsSubquotient Z₀
      (Q.nilradicalCohomology hB (I Z₀) R) := by
  let hC := C.ambientPoints
  letI : EnoughInjectives (GKModule.{u} Q.parabolicPair) :=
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
  obtain ⟨g, hg⟩ := C.exists_selectedCompactTypeHom Z₀ S δ hd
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
theorem correspondingInducing_subquotient_of_inductionNilradical
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ lambdaA : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (Z' : CorrespondingLeviDatum C X μ lambdaA)
    (k : ℕ) (hk : k + 1 = Q.degree) :
    GKModule.IsSubquotient Z'.inducing
      (Q.nilradicalCohomology hB (I Z'.inducing) R) :=
  C.inducing_subquotient_of_inductionNilradical X μ lambdaA δ hδ hd «hλ» hq
    Z'.inducing Z'.irreducible Z'.realization Z'.parameter Z'.character Z'.lowestType Z'.lowestWeight
    Z'.lowest.2.1 Z'.lowest.1 Z'.weight_shift k hk


theorem correspondingInducing_subquotient_of_inductionNilradical_of_cost
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ lambdaA : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ lambdaA) (hq : C.ContainsLambdaAParabolic lambdaA)
    (Z' : CorrespondingLeviDatum C X μ lambdaA)
    (k : ℕ) (hk : k + 1 = Q.degree)
    (hcost : ∀ p, p ≤ k → ∀ (σ : CompactType A₀) η,
      σ.Occurs (Q.rightCohomologicalInduction p Z'.inducing).coaction →
      D.IsHighestWeight σ η → D.cost μ ≤ D.cost η) :
    GKModule.IsSubquotient Z'.inducing
      (Q.nilradicalCohomology hB (I Z'.inducing) R) := by
  exact C.correspondingInducing_subquotient_of_inductionNilradical
    X μ lambdaA δ hδ hd «hλ» hq Z' k hk

/-- Any ambient submodule containing a nonzero compact occurrence at the
bottom-layer grading detects the original irreducible inducing module in
its transverse nilradical cohomology. -/
theorem inducing_subquotient_of_restrictedInductionNilradical
    (Z₀ : L) (hZ : Z₀.IsIrreducible)
    (lam : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (τ : LeviCompactType B) (ξ μ lambdaA : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z₀.coaction)
    (hshift : μ = ξ + C.noncompactShift) («hλ» : C.IsLambdaA μ lambdaA)
    (hq : C.ContainsLambdaAParabolic lambdaA)
    (M : GKModule.{u} P.pairCoordinates) (i : M ⟶ I Z₀) [Mono i]
    (σ : LeviCompactType B) (ζ : C.Weight) (κ : CompactType A₀)
    (hσ : C.IsLeviHighestWeight σ ζ) (hσocc : σ.Occurs Z₀.coaction)
    (hκ : D.IsHighestWeight κ (ζ + C.noncompactShift))
    (f : P.compactTypePairLift C.ambientPoints κ ⟶
      (restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
        (P.compactLiePair_adjoint C.ambientPoints)).obj M) (hf : f ≠ 0)
    (k : ℕ) (hk : k + 1 = Q.degree) :
    GKModule.IsSubquotient Z₀ (Q.nilradicalCohomology C.leviPoints M R) := by
  let hC := C.ambientPoints
  letI : EnoughInjectives (GKModule.{u} Q.parabolicPair) :=
    enoughInjectives Q.parabolic_preservesBracket
  let J₀ := CategoryTheory.InjectiveResolution.of (Q.normalizedParabolic Z₀)
  obtain ⟨E⟩ := nonempty_finiteCoalgebraDecomposition hB C.levi_isLinearlyReductive
  letI := E.decidable
  let l₀ := CompactHecke.localUnit E.summand E.internal {E.trivial}
  have hl₀ := CompactHecke.integralAtTrivial_left E.summand E.internal E.trivial E.trivial_eq
  have h₀ := CompactHecke.integralAtTrivial_one E.summand E.internal E.trivial E.trivial_eq
  let n := k + 1
  let m := n + R
  let U₀ := (Q.parabolicZuckermanCoinduction.mapHomologicalComplex (s)).obj J₀.cocomplex
  let G := Q.resolvingNilradicalTotalFunctor hB
  let ε := Q.parabolicNilradicalTotalCounit hB J₀.cocomplex
  let Res := restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
    (P.compactLiePair_adjoint hC)
  let T := P.compactTypePairLift hC κ
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC)
    C.ambient_isLinearlyReductive T
  let eI : I Z₀ ≅ U₀.homology n :=
    eqToIso (congrArg (fun p ↦ Q.rightCohomologicalInduction p Z₀) hk.symm) ≪≫
      Q.rightInductionIso_resolvingCohomology hB Z₀ l₀ hl₀ h₀ J₀ n
  have htruncation :=
    exists_resolvingUpperTruncation_restriction U₀ k (i ≫ eI.hom)
  obtain ⟨S, j, hS, hright, hsupport, hlow, hFtop, hp, hj⟩ := htruncation
  let eM : S.X₃.homology n ≅ M :=
    eqToIso (congrArg (fun K : CochainComplex (GKModule.{u} P.pairCoordinates) ℕ ↦
      K.homology n) hright) ≪≫ HomologicalComplex.singleObjHomologySelfIso (s) n M
  letI := hp
  letI := hj
  let π := Res.map (S.X₂.homologyπ n)
  let q := Res.map (HomologicalComplex.homologyMap S.g n ≫ eM.hom)
  letI : Epi π := epi_of_surjective π (surjective_of_epi (S.X₂.homologyπ n))
  letI : Epi q := epi_of_surjective q
    (surjective_of_epi (HomologicalComplex.homologyMap S.g n ≫ eM.hom))
  obtain ⟨a, ha⟩ := Projective.factors f q
  obtain ⟨b, hb⟩ := Projective.factors a π
  have hbn : b ≫ Res.map (HomologicalComplex.cyclesMap j n) ≫
      Res.map (U₀.homologyπ n) ≠ 0 := by
    intro hzero
    rw [← Functor.map_comp, ← HomologicalComplex.homologyπ_naturality,
      Functor.map_comp, ← Category.assoc, show b ≫ Res.map (S.X₂.homologyπ n) = a from hb]
      at hzero
    have hmono : Mono (Res.map (HomologicalComplex.homologyMap j n)) :=
      mono_of_injective _ (injective_of_mono (HomologicalComplex.homologyMap j n))
    letI := hmono
    have hz : a = 0 := (cancel_mono (Res.map (HomologicalComplex.homologyMap j n))).mp
      (hzero.trans CategoryTheory.Limits.zero_comp.symm)
    exact hf (ha.symm.trans (by rw [hz, zero_comp]))
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest hC D κ
    (ζ + C.noncompactShift) hκ
  let s₀ := ζ C.compactGrading + Q.determinantTrace Q.gradingInLevi
  have hs₀ := C.normalizedLevi_grading_of_occurring_highestWeight Z₀ lam hχ σ ζ hσ hσocc
  have hbnd : ((ζ + C.noncompactShift) C.compactGrading).re +
      (Q.compactRadicalTrace hC hB (C.tangent C.compactGrading)).re ≤ s₀.re := by
    dsimp only [s₀]
    rw [C.determinantTrace_eq_compactRadicalTrace_add_noncompactShift]
    simp only [LinearMap.add_apply, Complex.add_re]
    linarith
  obtain ⟨t, φ, hφ⟩ := transverseVolumePair (Q := Q)
  have hε := C.rightInduction_prescribedRestrictedCounit_nonzero T l₀ hl₀ h₀ Z₀ J₀
    k hk s₀ hs₀ (P.compactTypePairLift_irreducible hC κ) (ζ + C.noncompactShift)
    v hv hcart hpos hbnd j b hbn φ t hφ
  have hm : m = Module.finrank ℂ Q.u :=
    (congrArg (· + R) hk).trans (totalDegreeOfRadical (Q := Q))
  let eZ : (Q.parabolicNilradicalTargetTotal hB J₀.cocomplex).homology m ≅ Z₀ :=
    eqToIso (congrArg (fun r ↦ (Q.parabolicNilradicalTargetTotal hB J₀.cocomplex).homology r) hm) ≪≫
    (Q.normalizedParabolicTopTotalCohomologyIso hB Z₀ J₀).symm
  let c := HomologicalComplex.homologyMap (G.map j ≫ ε) m ≫ eZ.hom
  have hc : c ≠ 0 := fun h ↦ hε ((cancel_mono eZ.hom).mp (h.trans CategoryTheory.Limits.zero_comp.symm))
  have hsurj := GKModule.surjective_of_nonzero_of_irreducible c hZ hc
  let eTop : ((G).obj S.X₃).homology m ≅ Q.nilradicalCohomology hB M R :=
    eqToIso (congrArg (fun K : CochainComplex (GKModule.{u} P.pairCoordinates) ℕ ↦
      ((G).obj K).homology m) hright) ≪≫ Q.resolvingNilradicalTotalSingle_homologyIso hB M n R
  letI := hsupport
  let j₀ := resolvingUpperTruncationInclusion S.X₁ n
  letI : IsIso j₀ :=
    (HomologicalComplex.isIso_ιTruncLE_iff S.X₁ (initialCochainEmbedding n)).mpr hsupport
  have hL : ¬ τ.Occurs (((G).obj S.X₁).homology m).coaction := by
    intro hocc
    refine Q.resolvingNilradicalTotalUpper_type_absent hB C.levi_isLinearlyReductive
      τ S.X₁ n m (Nat.le_add_right n R) ?_
      ((leviType_occurs_pairIso_iff
        (asIso (HomologicalComplex.homologyMap (G.map j₀) m)) τ).mpr hocc)
    intro p hp hocc'
    rcases lt_or_eq_of_le hp with hlt | rfl
    · obtain ⟨ep⟩ := hlow p hlt
      let hχI := Q.rightInductionIso_resolvingCohomology hB Z₀ l₀ hl₀ h₀ J₀ p
      exact C.prescribedType_absent_of_other_induction_degree Z₀ τ ξ μ lambdaA hτocc hτ
        hshift «hλ» hq lam hχ p (m - p) (by dsimp [n] at hlt; omega)
        (by dsimp [m]; omega)
        ((leviType_occurs_pairIso_iff
          (Q.resolvingNilradicalIso_of_pairIso hB (ep ≪≫ hχI.symm) (m - p)) τ).mp hocc')
    · let d := Q.nilradicalCohomologyFunctor hB (m - n)
      letI : d.PreservesZeroMorphisms := by
        unfold d ProperThetaStableParabolic.nilradicalCohomologyFunctor
        infer_instance
      have hiso₀ := Q.nilradicalCohomologyFunctor_obj_iso hB (S.X₁.homology n) (m - n)
      obtain ⟨ed⟩ := hiso₀
      have hz := (d.map_isZero hFtop).of_iso ed
      obtain ⟨a₀, ha₀⟩ := hocc'
      apply ha₀
      apply LinearMap.ext
      intro w
      exact LinearMap.congr_fun (congrArg linearMap (hz.eq_of_src (𝟙 _) 0)) (a₀ w)
  exact C.nilradicalSubquotient_of_filteredCounit m Z₀ _ hZ τ hτocc (S.map G)
    (Q.resolvingNilradicalTotalFunctor_shortExact hB S hS) c hsurj hL eTop

/-- In the actual induced module, the prescribed nilradical cohomology
retains the entire shifted compact multiplicity of a corresponding datum. -/
theorem inducing_full_cohomologyMultiplicity
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z₀ : L) (hZ : Z₀.IsIrreducible) (S₀ : BottomLayerSubquotient Q Z₀ X)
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
    C.inducing_subquotient_of_inductionNilradical X μ «λ» δ hδ hd «hλ» hq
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
theorem inducing_subquotient_of_selectedNilradical
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z₀ : L) (hZ : Z₀.IsIrreducible) (S : BottomLayerSubquotient Q Z₀ X)
    (lam : Module.Dual ℂ Q.C.h) (hparam : Q.HasLeviInfinitesimalCharacter Z₀ lam)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hτocc : τ.Occurs Z₀.coaction) (hshift : μ = ξ + C.noncompactShift)
    (hfinite : letI := τ.action; letI := Z₀.coaction
      Module.Finite ℂ (Hom ℂ B (Fin τ.dim → ℂ) Z₀.V))
    (k : ℕ) (hk : k + 1 = Q.degree) :
    GKModule.IsSubquotient Z₀
      (Q.nilradicalCohomology C.leviPoints X.toGKModule R) := by
  have hI := C.rightInduction_occurring_grading_ge Z₀ lam hparam
    τ ξ μ hτ hτocc hshift Q.degree
  have hsub := C.inducing_subquotient_of_inductionNilradical
    X μ «λ» δ hδ hd «hλ» hq Z₀ hZ S lam hparam τ ξ hτ hτocc hshift k hk
  have hfull₀ :=
    C.inducing_full_cohomologyMultiplicity X μ «λ» δ hδ hd «hλ» hq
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
theorem correspondingInducing_subquotient_of_selectedNilradical
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z : CorrespondingLeviDatum C X μ «λ») (k : ℕ) (hk : k + 1 = Q.degree) :
    GKModule.IsSubquotient Z.inducing
      (Q.nilradicalCohomology C.leviPoints X.toGKModule R) :=
  C.inducing_subquotient_of_selectedNilradical X μ «λ» δ hδ hd «hλ» hq
    Z.inducing Z.irreducible Z.realization Z.parameter Z.character Z.lowestType Z.lowestWeight
    Z.lowest.2.1 Z.lowest.1 Z.weight_shift ((Z.inducing.admissible Z.harishChandra) _ _ Z.lowestType.simple) k hk


/-- A corresponding inducing module is recovered in the selected
constituent whenever the realization retains the prescribed multiplicity
under its inclusion and quotient. -/
theorem correspondingInducing_subquotient_of_fullPrescribedMultiplicity
    {V : Type u} [AddCommGroup V] [Module ℂ V] (X : HarishChandraAction P V)
    (μ «λ» : C.Weight) (δ : CompactType A₀)
    (hδ : D.IsHighestWeight δ μ) (hd : δ.Occurs X.compactAction)
    («hλ» : C.IsLambdaA μ «λ») (hq : C.ContainsLambdaAParabolic «λ»)
    (Z : CorrespondingLeviDatum C X μ «λ») (k : ℕ) (hk : k + 1 = Q.degree)
    (hm : letI := δ.action
      letI := Z.realization.source.coaction
      letI := (I Z.inducing).coaction
      letI := X.compactAction
      Function.Surjective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines Z.realization.inclusion))) ∧
      Function.Injective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines Z.realization.quotient)))) :
    GKModule.IsSubquotient Z.inducing (Q.nilradicalCohomology C.leviPoints X.toGKModule R) := by
  exact C.selected_nilradicalSubquotient_transfer_of_inductionGrading Z.inducing Z.irreducible
    Z.realization δ μ «λ» hδ «hλ» hq Z.lowestType Z.lowestWeight Z.lowest.2.1 Z.lowest.1
    Z.weight_shift Z.parameter Z.character hm
    (C.correspondingInducing_subquotient_of_inductionNilradical X μ «λ» δ hδ hd «hλ» hq Z k hk)

end ActualResolution

end ClassicalFPP.BottomLayerCartan
