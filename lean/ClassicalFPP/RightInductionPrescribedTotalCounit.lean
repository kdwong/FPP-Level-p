import ClassicalFPP.RightInductionResolvingTotalComparison
import ClassicalFPP.RightInductionNilradicalTotalCut
import ClassicalFPP.ZuckermanRelativeTensorProjection

noncomputable section

set_option maxHeartbeats 1050000

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["rightInduction_prescribedTotalCounit_on_transverse_cycle",
    "rightInduction_prescribedTotalCounit_nonzero",
    "rightInduction_prescribedRestrictedCounit_nonzero",
    "rightInduction_prescribedTruncatedCounit_nonzero"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits WithConv CochainComplex.HomComplex LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.LieCochain
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "K" => P.compactLiePair hC
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "N" => P.k.comap Q.u.incl
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation "Coind" => Q.lieCoinductionFunctor
local notation:max "X" W:arg => (Coind).obj W
local notation:max "Y" W:arg => (ResM).obj (X W)
set_option hygiene false in
local notation "PMod" => Representations.{u} Q.parabolicPair
local notation:max "T₀" T:arg => restrictCompact (Q.compactLiePairRestriction hC) T
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB
local notation:max "GW" T:arg W:arg => (G T).obj (Y W)
local notation:max "Rel" T:arg W:arg => relativePairCochains (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (GW T W)
local notation:max "d" T:arg W:arg => relativePairCochainDifferential (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (GW T W) (Q.compactLeviTangentPair_full hC hB)
set_option hygiene false in
local notation:max "ε" W:arg => RationalCoinduction.evaluation.{u, u, u} Q.q W Q.ambient_preservesBracket
local notation "radicalIncl" => LieSubalgebra.inclusion Q.radical_le_parabolic
local notation:max "ρ" W:arg => ((W).action.comp ((radicalIncl).comp (N).incl)).toLinearMap

attribute [local instance] ClassicalFPP.Representations.finiteDimensional_restrictCompact

variable (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

local notation "hQ" => Q.compactLeviTangentPair_full hC hB
local notation "hred" => C.levi_isLinearlyReductive
local notation "R" => Q.noncompactRadicalDegree
local notation "Ldet" => ⋀[ℂ]^R (Q.u ⧸ (N).toSubmodule)
local notation "J" => C.compactTypeProjectiveResolution T
local notation:max "κ" W:arg => relativePairTensorCochainIso (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (hQ) (hred) (T₀ T) (Y W)
local notation:max "Pᵥ" W:arg n:arg => Q.parabolicNilradicalEval hB W (n + R)

open scoped BigOperators

attribute [local instance] Representations.hasTotal_natCochain

variable (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l)
  (h₁ : l (1 : B) = 1) (Z : Representations.{u} Q.leviPair)
  (I : CategoryTheory.InjectiveResolution (Q.normalizedParabolic Z))

local notation "Ic" => Q.parabolicResolvingCompactResolution hC hB l hl h₁ Z I
local notation "s" => ComplexShape.up ℕ
local notation:max "W" p:arg => I.cocomplex.X p
local notation:max "Ndiag" n:arg => NatCochainDiagonal n
local notation:max "HomC" n:arg => CochainComplex.HomComplex.Cochain (J).cochainComplex (Ic).cochainComplex n
local notation:max "ev" v:arg φ:arg p:arg a:arg => C.resolvingRelativeHomToParabolicCochain T (W p) v φ a

local notation "K₁" => (((Q.parabolicZuckermanCoinduction ⋙
   restrictCompactFunctor Q.compactPairRestriction ⋙ Q.nilradicalComplexAtLeviFunctor hB).mapHomologicalComplex
     (s)).obj I.cocomplex)
local notation "U" => (Q.parabolicZuckermanCoinduction.mapHomologicalComplex (s)).obj I.cocomplex
local notation "ε" => Q.parabolicNilradicalTotalCounit hB I.cocomplex
local notation "εᵣ" => HomologicalComplex₂.total.map
  (Q.parabolicNilradicalResolvingCounit hB I.cocomplex) (s)
local notation "ResL" => restrictCompactFunctor Q.compactPairRestriction
local notation "rK" => Q.compactLiePairRestriction hC
local notation "hP'" => P.compactLiePair_preservesBracket hC
local notation "hfull" => P.compactLiePair_full hC
local notation "hAred" => C.ambient_isLinearlyReductive
set_option hygiene false in
local notation "V" => (ResM).obj (Q.normalizedCoinduced.{u, u, u} Z)
local notation "RG" => zuckermanDerived (hP') (hP) (rK).coordinate.toCoalgHom.toLinearMap
local notation:max "rel" E:arg n:arg => zuckermanCompactHomIsoRelativeCohomology (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (hQ) (hred) (rK) (hP') (hfull) (hAred) T (V) E n

private theorem closedSummandInTotalDegree
    (D₀ : HomologicalComplex₂ (Representations.{u} Q.leviPair) (s) (s))
    (p q m : ℕ) (h : p + q = m) (x : ((D₀.X p).X q).V)
    (hp : linearMap ((D₀.d p (p + 1)).f q) x = 0)
    (hq : linearMap ((D₀.X p).d q (q + 1)) x = 0) :
    ∃ z : ((D₀.total (s)).cycles m).V,
      linearMap ((D₀.total (s)).iCycles m) z =
        linearMap (D₀.ιTotal (s) p q m h) x := by
  subst m
  exact Representations.exists_total_cycle_of_closed_summand D₀ p q x hp hq

private theorem totalClassMapOfSummand
    {D₀ D₁ : HomologicalComplex₂ (Representations.{u} Q.leviPair) (s) (s)}
    (f : D₀ ⟶ D₁) (p q m : ℕ) (h : p + q = m)
    {v : ((D₀.X p).X q).V} {w : ((D₁.X p).X q).V}
    {x : ((D₀.total (s)).cycles m).V} {y : ((D₁.total (s)).cycles m).V}
    (hx : linearMap ((D₀.total (s)).iCycles m) x =
      linearMap (D₀.ιTotal (s) p q m h) v)
    (hy : linearMap ((D₁.total (s)).iCycles m) y =
      linearMap (D₁.ιTotal (s) p q m h) w)
    (hvw : linearMap ((f.f p).f q) v = w) :
    linearMap (HomologicalComplex.homologyMap (HomologicalComplex₂.total.map f (s)) m)
      (linearMap ((D₀.total (s)).homologyπ m) x) =
        linearMap ((D₁.total (s)).homologyπ m) y := by
  let a := HomologicalComplex₂.total.map f (s)
  have hc : linearMap (HomologicalComplex.cyclesMap a m) x = y := by
    apply injective_of_mono ((D₁.total (s)).iCycles m)
    have hι := LinearMap.congr_fun (congrArg linearMap (HomologicalComplex.cyclesMap_i a m)) x
    have hs := HomologicalComplex₂.ιTotal_map D₀ D₁ f (s) p q m h
    exact hι.trans ((congrArg (linearMap (a.f m)) hx).trans
      ((LinearMap.congr_fun (congrArg linearMap hs) v).trans
        ((congrArg (linearMap (D₁.ιTotal (s) p q m h)) hvw).trans hy.symm)))
  have hn := LinearMap.congr_fun (congrArg linearMap (HomologicalComplex.homologyπ_naturality a m)) x
  exact hn.trans (congrArg (linearMap ((D₁.total (s)).homologyπ m)) hc)

private theorem nonzeroOfClassLift
    {E₀ E₁ E₂ : CochainComplex (Representations.{u} Q.leviPair) ℕ}
    (a : E₀ ⟶ E₁) (e : E₁ ⟶ E₂) (m : ℕ)
    {x : (E₀.homology m).V} {y : (E₁.homology m).V}
    (h : linearMap (HomologicalComplex.homologyMap a m) x = y)
    (he : linearMap (HomologicalComplex.homologyMap e m) y ≠ 0) :
    HomologicalComplex.homologyMap (a ≫ e) m ≠ 0 := by
  intro hz
  have hc := (HomologicalComplex.homologyMap_comp a e m).symm.trans hz
  exact he ((congrArg (linearMap (HomologicalComplex.homologyMap e m)) h.symm).trans
    (LinearMap.congr_fun (congrArg linearMap hc) x))

private abbrev detectedCycle
    {E₀ E₁ : CochainComplex (Representations.{u} Q.leviPair) ℕ}
    (e : E₀ ⟶ E₁) (m : ℕ) (x : (E₀.cycles m).V) : Prop :=
  linearMap (HomologicalComplex.homologyMap e m) (linearMap (E₀.homologyπ m) x) ≠ 0

private abbrev detectedSummand
    {D₀ D₁ : HomologicalComplex₂ (Representations.{u} Q.leviPair) (s) (s)}
    (f : D₀ ⟶ D₁) (p q m : ℕ) (h : p + q = m) (v : ((D₀.X p).X q).V) : Prop :=
  ∃ x : ((D₀.total (s)).cycles m).V,
    linearMap ((D₀.total (s)).iCycles m) x = linearMap (D₀.ιTotal (s) p q m h) v ∧
    detectedCycle (Q := Q) (HomologicalComplex₂.total.map f (s)) m x

private abbrev detectedInDegree
    {E₀ E₁ : CochainComplex (Representations.{u} Q.leviPair) ℕ} (e : E₀ ⟶ E₁) (m : ℕ) : Prop :=
  ∃ x : (E₀.cycles m).V, detectedCycle (Q := Q) e m x

/-- A summand closed in both directions gives a nonzero image in total cohomology
if its image under the first map is detected by the second. -/
private theorem nonzeroOfDetectedSummandLift
    {D₀ D₁ D₂ : HomologicalComplex₂ (Representations.{u} Q.leviPair) (s) (s)}
    (f : D₀ ⟶ D₁) (e : D₁ ⟶ D₂) (p q m : ℕ) (h : p + q = m)
    (v : ((D₀.X p).X q).V) (w : ((D₁.X p).X q).V)
    (hp : linearMap ((D₀.d p (p + 1)).f q) v = 0)
    (hq : linearMap ((D₀.X p).d q (q + 1)) v = 0)
    (hvw : linearMap ((f.f p).f q) v = w)
    (he : detectedSummand (Q := Q) e p q m h w) :
    HomologicalComplex.homologyMap
      (HomologicalComplex₂.total.map f (s) ≫ HomologicalComplex₂.total.map e (s)) m ≠ 0 := by
  obtain ⟨x, hx⟩ := closedSummandInTotalDegree (Q := Q) D₀ p q m h v hp hq
  obtain ⟨y, hy, hy'⟩ := he
  have hπ := totalClassMapOfSummand (Q := Q) f p q m h (v := v) (w := w)
    (x := x) (y := y) hx hy hvw
  exact nonzeroOfClassLift (Q := Q) (HomologicalComplex₂.total.map f (s))
    (HomologicalComplex₂.total.map e (s)) m hπ hy'

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
private theorem compactClassViaResolution
    (n : ℕ) (J₀ : CategoryTheory.InjectiveResolution (V))
    (g : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z))
    (f : T ⟶ ((RG) n).obj (V))
    (hf : g ≫ (Q.rightCohomologicalInduction_compactLieIso hC hB n Z).hom = f) :
    (Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB (hAred) (hred)
      T Z n).hom g = (rel J₀ n).hom f := by
  let _ : EnoughInjectives (Representations.{u} M) := enoughInjectives (hP)
  let src := ModuleCat.of ℂ (T ⟶ ((RG) n).obj (V))
  let tgt := (relativePairCochainComplex (H) (M) (L)
    (hP) (hi) hB (hinc) (hder) ((G T).obj (V)) (hQ)).homology n
  let c₀ := (Q.compactMultiplicityCohomologyIso hC hB (hAred) (hred) T Z n).hom
  let c₁ : src ⟶ tgt := (rel J₀ n).hom
  have h : c₀ = c₁ :=
    zuckermanCompactHomIsoRelativeCohomology_resolution (H) (M) (L)
      (hP) (hi) hB (hinc) (hder) (hQ) (hred) (rK) T (hP') (hfull) (hAred)
      (V) (CategoryTheory.InjectiveResolution.of (V)) J₀ n
  exact (Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology_apply
    hC hB (hAred) (hred) T Z n g).trans
      (congrArg₂ (fun (k : src ⟶ tgt) (x : src) ↦ k x) h hf)

set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- In the prescribed degree, restriction to the compact radical detects
every representative of a nonzero compact multiplicity class. -/
private theorem detect_compactClassViaResolution
    (n : ℕ) (hn : n = Q.degree)
    (s₀ : ℂ) (hs₀ : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s₀ • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s₀.re)
    (J₀ : CategoryTheory.InjectiveResolution (V))
    (f : T ⟶ ((RG) n).obj (V)) (hf : f ≠ 0) :
    let A := relativePairCochainComplex (H) (M) (L)
      (hP) (hi) hB (hinc) (hder) ((G T).obj (V)) (hQ)
    ∀ γ : A.cycles n, (rel J₀ n).hom f = A.homologyπ n γ →
      C.normalizedRelativeCounitOnCompactRadical T Z v n (A.iCycles n γ) ≠ 0 := by
  subst n
  intro A γ hγ
  let e := Q.rightCohomologicalInduction_compactLieIso hC hB Q.degree Z
  let fA := f ≫ e.inv
  have hfA : fA ≠ 0 := fun he ↦
    hf ((cancel_mono e.inv).mp (he.trans CategoryTheory.Limits.zero_comp.symm))
  have hcomp : fA ≫ e.hom = f :=
    (Category.assoc f e.inv e.hom).trans
      ((congrArg (f ≫ ·) e.inv_hom_id).trans (Category.comp_id f))
  have hclass := C.compactClassViaResolution T Z Q.degree J₀ fA f hcomp
  exact C.rightInduction_prescribedCompactCounit_cocycle_ne_zero T Z
    s₀ hs₀ hT μ v hv hcart hpos hbound fA hfA γ (hclass.trans hγ).symm

/-- If a closed summand maps to a representative of a nonzero class, the
induced map of total complexes detects that summand. -/
private theorem detectedSummand_of_nonzero_target
    {D₀ D₁ : HomologicalComplex₂ (Representations.{u} Q.leviPair) (s) (s)}
    (f : D₀ ⟶ D₁) (p q m : ℕ) (h : p + q = m)
    (v : ((D₀.X p).X q).V) {w : ((D₁.X p).X q).V}
    (hp : linearMap ((D₀.d p (p + 1)).f q) v = 0)
    (hq : linearMap ((D₀.X p).d q (q + 1)) v = 0)
    (hvw : linearMap ((f.f p).f q) v = w)
    (hw : ∃ y : ((D₁.total (s)).cycles m).V,
      linearMap ((D₁.total (s)).iCycles m) y = linearMap (D₁.ιTotal (s) p q m h) w ∧
      linearMap ((D₁.total (s)).homologyπ m) y ≠ 0) :
    detectedSummand (Q := Q) f p q m h v := by
  obtain ⟨x, hx⟩ := closedSummandInTotalDegree (Q := Q) D₀ p q m h v hp hq
  obtain ⟨y, hy, hy₀⟩ := hw
  have he := totalClassMapOfSummand (Q := Q) f p q m h hx hy hvw
  exact ⟨x, hx, fun hz ↦ hy₀ (he.symm.trans hz)⟩

/-- The value of the lifted compact intertwiner under evaluation at the
unit is the value of the parabolic counit on the original vector. -/
private theorem evaluate_compact_counit_lift
    (W₀ : PMod) (v : T.V) (y : ((Q.parabolicZuckermanCoinduction).obj W₀).V)
    (g : T₀ T ⟶ Y W₀) {T' : Representations.{u} (K)}
    {b : T ⟶ T'} {c : (restrictCompactFunctor (rK)).obj T' ⟶ Y W₀}
    (hg : g = (restrictCompactFunctor (rK)).map b ≫ c)
    (hy : linearMap c (linearMap b v) =
      linearMap ((restrictCompactZuckermanAdjunction Q.compactPairRestriction
        P.preservesBracket).counit.app ((Coind).obj W₀)) y) :
    RationalCoinduction.evaluation.{u, u, u} Q.q W₀ Q.ambient_preservesBracket
      (linearMap g v) = linearMap (Q.parabolicZuckermanCoinductionCounit.app W₀) y := by
  have h₀ : linearMap g v = linearMap c (linearMap b v) := by
    subst g
    rfl
  exact (congrArg (RationalCoinduction.evaluation.{u, u, u}
    Q.q W₀ Q.ambient_preservesBracket) (h₀.trans hy)).trans
      (Q.parabolicZuckermanCoinductionCounit_apply W₀ y).symm

include hl h₁

set_option maxHeartbeats 1450000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- A prescribed compact occurrence in positive degree maps nontrivially
to the total cohomology of the parabolic resolution under the actual counit. -/
theorem rightInduction_prescribedTotalCounit_on_transverse_cycle
    (k : ℕ) (hk : k + 1 = Q.degree)
    (s₀ : ℂ) (hs₀ : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s₀ • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s₀.re)
    (b : T ⟶ (ResK).obj ((U).cycles (k + 1)))
    (hb : b ≫ (ResK).map ((U).homologyπ (k + 1)) ≠ 0)
    (φ : Module.Dual ℂ Ldet) (t : Ldet) (ht : φ t = 1) :
    detectedSummand (Q := Q) (Q.parabolicNilradicalResolvingCounit hB I.cocomplex)
      (k + 1) (0 + R) (k + 1 + R) (congrArg (k + 1 + ·) (Nat.zero_add R))
      (C.topTransverseVector ((ResL).obj ((U).X (k + 1))) φ
        (linearMap ((U).iCycles (k + 1)) (linearMap b v))) := by
  have hNv := C.compactHighestVector_radical_action_eq_zero T hT μ v hv hcart hpos
  have hrep₀ := Q.exists_parabolicResolvingCompactCounitRepresentative
    hC hB l hl h₁ Z I T (k + 1) b
  obtain ⟨f, β, hβ, hfn, hε⟩ := hrep₀
  have hcomp₀ :=
    exists_zuckermanCompactHomIsoRelativeCohomology_homotopy (H) (M) (L) (hP) (hi)
      hB (hinc) (hder) (hQ) (hred) (rK) (hP') (hfull) (hAred) T (V) (Ic) k f β hβ
  obtain ⟨α, θ, γ, hγ, hα, hγθ, _, hf, hg, ⟨hh⟩⟩ := hcomp₀
  let f₀ := ((J).complex.linearYonedaObj ℂ (V)).iCycles (k + 1) θ
  let g₀ := (injectiveExtCochains («R» := ℂ) (Ic) (T₀ T)).iCycles (k + 1) α
  have hnonzero : C.normalizedRelativeCounitOnCompactRadical T Z v (k + 1)
      ((κ (Q.normalizedParabolic Z)).hom.f (k + 1) f₀) ≠ 0 := by
    have hvalue := C.detect_compactClassViaResolution T Z (k + 1) hk
      s₀ hs₀ hT μ v hv hcart hpos hbound (Ic) f (hfn hb) γ hγ
    intro hz
    exact hvalue ((congrArg (C.normalizedRelativeCounitOnCompactRadical T Z v (k + 1)) hγθ).trans hz)
  have hclass₀ := C.resolvingHomToParabolicTotal_injective_nonzeroClass
    T l hl h₁ Z I k hk v hNv φ t ht f₀ hf g₀ hg hnonzero hh
  let y₀ := linearMap ((U).iCycles (k + 1)) (linearMap b v)
  let x₀ := C.topTransverseVector ((ResL).obj ((U).X (k + 1))) φ y₀
  have hbiv := C.topTransverseVector_resolving_lift (U) (k + 1) T b v hNv φ
  have hval := C.evaluate_compact_counit_lift T (W (k + 1)) v y₀ g₀ hα (hε v)
  have hterm := C.resolvingRelativeHomToParabolicCochain_injective_endpoint T (W (k + 1))
    v φ g₀ y₀ hval
  exact detectedSummand_of_nonzero_target (Q := Q)
    (Q.parabolicNilradicalResolvingCounit hB I.cocomplex)
    (k + 1) (0 + R) (k + 1 + R) (congrArg (k + 1 + ·) (Nat.zero_add R))
    x₀ hbiv.2 hbiv.1 hterm hclass₀

/-- The comparison detects a nonzero class in the image of the total counit. -/
theorem rightInduction_prescribedTotalCounit_nonzero
    (k : ℕ) (hk : k + 1 = Q.degree)
    (s₀ : ℂ) (hs₀ : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s₀ • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s₀.re)
    (b : T ⟶ (ResK).obj ((U).cycles (k + 1)))
    (hb : b ≫ (ResK).map ((U).homologyπ (k + 1)) ≠ 0)
    (φ : Module.Dual ℂ Ldet) (t : Ldet) (ht : φ t = 1) :
    detectedInDegree (Q := Q) (εᵣ) (k + 1 + R) := by
  have hcycle₁ := C.rightInduction_prescribedTotalCounit_on_transverse_cycle
    T l hl h₁ Z I k hk s₀ hs₀ hT μ v hv hcart hpos hbound b hb φ t ht
  exact Exists.imp (fun _ hx ↦ hx.2) hcycle₁

local notation "Gtot" => Q.resolvingNilradicalTotalFunctor hB
local notation:max "Ucap" n:arg => resolvingUpperTruncation (U) n
local notation:max "capi" n:arg => resolvingUpperTruncationInclusion (U) n
local notation "ResNil" => (ResL) ⋙ Q.nilradicalComplexAtLeviFunctor hB
local notation:max "Kcap" n:arg => ((ResNil).mapHomologicalComplex (s)).obj (Ucap n)

section
omit hl h₁

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
set_option backward.isDefEq.respectTransparency false in
/-- The transverse class is natural for a map of resolving complexes. If its
image is detected in the target, the composite is nonzero on cohomology. -/
private theorem nonzeroOfTransverseSummandLift
    {V' U' : CochainComplex (Representations.{u} P.pairCoordinates) ℕ}
    (i : V' ⟶ U') (n : ℕ) (b' : T ⟶ (ResK).obj (V'.cycles n)) (v : T.V)
    (hNv : ∀ x : N, T.action (Q.compactRadicalCompactIncl x) v = 0) (φ : Module.Dual ℂ Ldet)
    {D₂ : HomologicalComplex₂ (Representations.{u} Q.leviPair) (s) (s)}
    (e : ((ResNil).mapHomologicalComplex (s)).obj U' ⟶ D₂)
    (he : detectedSummand (Q := Q) e n (0 + R) (n + R) (congrArg (n + ·) (Nat.zero_add R))
      (C.topTransverseVector ((ResL).obj (U'.X n)) φ
        (linearMap (U'.iCycles n)
          (linearMap (b' ≫ (ResK).map (HomologicalComplex.cyclesMap i n)) v)))) :
    HomologicalComplex.homologyMap
      ((Gtot).map i ≫ HomologicalComplex₂.total.map e (s)) (n + R) ≠ 0 := by
  have hy := C.topTransverseVector_resolving_lift V' n T b' v hNv φ
  let y₀ := linearMap (V'.iCycles n) (linearMap b' v)
  let z₀ := C.topTransverseVector ((ResL).obj (V'.X n)) φ y₀
  let w₀ := C.topTransverseVector ((ResL).obj (U'.X n)) φ
    (linearMap (U'.iCycles n) (linearMap (b' ≫ (ResK).map (HomologicalComplex.cyclesMap i n)) v))
  have hval := (LinearMap.congr_fun (congrArg linearMap
    (HomologicalComplex.cyclesMap_i i n)) (linearMap b' v)).symm
  have hw := (C.topTransverseVector_map ((ResL).map (i.f n)) φ y₀).trans
    (congrArg (C.topTransverseVector ((ResL).obj (U'.X n)) φ) hval)
  let f := ((ResNil).mapHomologicalComplex (s)).map i
  have hn := nonzeroOfDetectedSummandLift (Q := Q) f e n (0 + R) (n + R)
    (congrArg (n + ·) (Nat.zero_add R)) z₀ w₀ hy.2 hy.1 hw he
  exact hn

end

/-- A compact occurrence whose lift lies in the cycles of a resolving
complex over the original resolution is detected by the restricted counit. -/
theorem rightInduction_prescribedRestrictedCounit_nonzero
    (k : ℕ) (hk : k + 1 = Q.degree)
    (s₀ : ℂ) (hs₀ : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s₀ • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s₀.re)
    {V' : CochainComplex (Representations.{u} P.pairCoordinates) ℕ} (i : V' ⟶ U)
    (b' : T ⟶ (ResK).obj (V'.cycles (k + 1)))
    (hb' : b' ≫ (ResK).map (HomologicalComplex.cyclesMap i (k + 1)) ≫
      (ResK).map ((U).homologyπ (k + 1)) ≠ 0)
    (φ : Module.Dual ℂ Ldet) (t : Ldet) (ht : φ t = 1) :
    HomologicalComplex.homologyMap ((Gtot).map i ≫ (ε)) (k + 1 + R) ≠ 0 := by
  let n := k + 1
  let b := b' ≫ (ResK).map (HomologicalComplex.cyclesMap i n)
  have hb : b ≫ (ResK).map ((U).homologyπ n) ≠ 0 :=
    fun hz ↦ hb' ((Category.assoc _ _ _).symm.trans hz)
  have hcycle₂ := C.rightInduction_prescribedTotalCounit_on_transverse_cycle
    T l hl h₁ Z I k hk s₀ hs₀ hT μ v hv hcart hpos hbound b hb φ t ht
  have hNv := C.compactHighestVector_radical_action_eq_zero T hT μ v hv hcart hpos
  have hn := C.nonzeroOfTransverseSummandLift T i n b' v hNv φ
    (Q.parabolicNilradicalResolvingCounit hB I.cocomplex) hcycle₂
  exact hn

/-- The good upper truncation preserves nonvanishing of the counit on a
prescribed compact occurrence. -/
theorem rightInduction_prescribedTruncatedCounit_nonzero
    (k : ℕ) (hk : k + 1 = Q.degree)
    (s₀ : ℂ) (hs₀ : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s₀ • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s₀.re)
    (b' : T ⟶ (ResK).obj ((Ucap (k + 1)).cycles (k + 1)))
    (hb' : b' ≫ (ResK).map ((Ucap (k + 1)).homologyπ (k + 1)) ≠ 0)
    (φ : Module.Dual ℂ Ldet) (t : Ldet) (ht : φ t = 1) :
    HomologicalComplex.homologyMap ((Gtot).map (capi (k + 1)) ≫ (ε)) (k + 1 + R) ≠ 0 := by
  let n := k + 1
  let i := capi n
  let _ : QuasiIsoAt i n :=
    (U).quasiIsoAt_ιTruncLE (initialCochainEmbedding n) (j := ⟨n, le_rfl⟩) rfl
  refine C.rightInduction_prescribedRestrictedCounit_nonzero T l hl h₁ Z I k hk
    s₀ hs₀ hT μ v hv hcart hpos hbound i b' ?_ φ t ht
  rw [← Functor.map_comp, ← HomologicalComplex.homologyπ_naturality,
    Functor.map_comp, ← Category.assoc]
  intro hz
  exact hb' ((cancel_mono ((ResK).map (HomologicalComplex.homologyMap i n))).mp
    (hz.trans CategoryTheory.Limits.zero_comp.symm))

end ClassicalFPP.BottomLayerCartan
