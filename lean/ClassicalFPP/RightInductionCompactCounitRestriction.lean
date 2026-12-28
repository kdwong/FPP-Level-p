import ClassicalFPP.RightBottomLayerCochainDetermination
import ClassicalFPP.RightCoinductionInvariantCounit
import ClassicalFPP.TopCochainProjection
import ClassicalFPP.ParabolicNormalizedTopCohomology

/-! Restriction of the relative compact cochains to the positive
compact nilradical and evaluation of the normalized coefficient. -/

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["rightInduction_prescribedRelativeCounitOnCompactRadical_ne_zero",
    "rightInduction_prescribedCompactCounit_cocycle_ne_zero",
    "rightInduction_prescribedCompactCounit_nonzero_target_class"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option maxHeartbeats 1050000

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule
open ClassicalFPP.Representations ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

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
local notation "S" => Q.degree
local notation "N" => P.k.comap Q.u.incl
local notation "r" => Q.compactRadicalCompactIncl
local notation "bN" => (LieAlgebra.ad ℂ N).toLinearMap
local notation "bK" => (LieAlgebra.ad ℂ P.k).toLinearMap
local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)
local notation "ResM" => restrictLieFunctor P.k.incl
  (Q.compactLieAtLeviGroup_inclusion hC) (Q.compactLieAtLeviGroup_adjoint hC)
local notation:max "I" Z:arg => Q.rightCohomologicalInduction S Z
set_option hygiene false in
local notation:max "X" Z:arg => Q.normalizedCoinduced.{u, u, u} Z
local notation:max "Y" Z:arg => (ResM).obj (X Z)
local notation:max "T₀" T:arg => restrictCompact (Q.compactLiePairRestriction hC) T
local notation:max "G" T:arg => tensorRight (finiteDualModule hB (T₀ T)) hB
local notation:max "GZ" T:arg Z:arg => (G T).obj (Y Z)
local notation:max "Rel" T:arg Z:arg => relativePairCochains (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (GZ T Z)
local notation:max "δ" T:arg Z:arg => relativePairCochainDifferential (H) (M) (L)
  (hP) (hi) hB (hinc) (hder) (GZ T Z) (Q.compactLeviTangentPair_full hC hB)
local notation "c" => Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology
  hC hB C.ambient_isLinearlyReductive C.levi_isLinearlyReductive

attribute [local instance] ClassicalFPP.Representations.finiteDimensional_restrictCompact

variable (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V] (Z : Representations.{u} Q.leviPair)

/-- A compact highest vector is killed by the compact positive
nilradical. Its action strictly increases real grading. -/
theorem compactHighestVector_radical_action_eq_zero
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0) :
    ∀ x : N, T.action (r x) v = 0 := by
  let A : Module.End ℂ T.V := T.action Q.compactGradingElement
  let F : P.k →ₗ[ℂ] T.V := (LinearMap.applyₗ (R := ℂ) (M₂ := T.V) v).comp T.action.toLinearMap
  have hgrade : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hvgrade : A v = μ C.compactGrading • v := by
    change T.action Q.compactGradingElement v = _
    rw [hgrade, hcart]
  have hgrade₀ := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  obtain ⟨_, _, hmax⟩ := hgrade₀
  have hkill : Q.compactRadicalSubspace ≤ LinearMap.ker F := by
    rw [Q.compactRadicalSubspace_eq_gradingPart]
    refine iSup₂_le fun b hb x hx ↦ LinearMap.mem_ker.mpr ?_
    have hxg := Module.End.mem_eigenspace_iff.mp hx
    have h := C.compactAction_pow_mem_gradingEigenspace T Q.compactGradingElement
      x b (μ C.compactGrading) v hxg (Module.End.mem_eigenspace_iff.mpr hvgrade) 1
    have he : F x ∈ A.eigenspace (μ C.compactGrading + b) := by
      rw [pow_one, Nat.cast_one, one_mul] at h
      exact h
    have hlt : (μ C.compactGrading).re < (μ C.compactGrading + b).re := by
      rw [Complex.add_re]
      exact lt_add_of_pos_right _ hb
    exact (Submodule.mem_bot ℂ).mp ((hmax _ hlt) ▸ he)
  intro x
  exact hkill (show r x ∈ Q.compactRadicalSubspace from x.val.property)

/-- Evaluation on the compact vector and at the enveloping-algebra
unit. The coefficient space is the original inducing vector space. -/
def normalizedCompactCoefficientEvaluation (v : T.V) : (GZ T Z).V →ₗ[ℂ] Z.V :=
  (Q.normalizedCoinductionCounit Z).comp
    ((LinearMap.applyₗ (R := ℂ) (M₂ := (Y Z).V) v).comp
      (tensorDualEval hB (T₀ T) (Y Z)).toLinearMap)

local notation:max "ev" v:arg => C.normalizedCompactCoefficientEvaluation T Z v

private theorem normalizedCompactCoefficientEvaluation_radical (v : T.V)
    (hv : ∀ x : N, T.action (r x) v = 0) (x : N) (y : (GZ T Z).V) :
    ev v ((GZ T Z).action (r x) y) = 0 := by
  change Q.normalizedCoinductionCounit Z
    (tensorDualEval hB (T₀ T) (Y Z) ((GZ T Z).action (r x) y) v) = 0
  have ht := tensorDualEval_action hB (T₀ T) (Y Z) (r x) y v
  have h : (T₀ T).action (r x) v = 0 := hv x
  rw [h, map_zero, sub_zero] at ht
  refine (congrArg (Q.normalizedCoinductionCounit Z) ht).trans ?_
  have he := Q.normalizedCoinductionCounit_radical Z (x : Q.u)
    (tensorDualEval hB (T₀ T) (Y Z) y v)
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at he
  exact he

/-- Restriction to the positive compact nilradical followed by
evaluation of the coefficient. The compact nilradical acts trivially
on the target of this evaluation. -/
def normalizedRelativeCounitOnCompactRadical (v : T.V) (n : ℕ)
    (f : Rel T Z n) : Cochain N Z.V n :=
  (ev v).compAlternatingMap (f.val.compLinearMap (r).toLinearMap)

local notation:max "eN" v:arg => C.normalizedRelativeCounitOnCompactRadical T Z v

/-- The cochain restriction commutes with the compact nilradical
differential, when the chosen compact vector is invariant under the
positive compact nilradical. -/
theorem normalizedRelativeCounitOnCompactRadical_d (v : T.V)
    (hv : ∀ x : N, T.action (r x) v = 0) (n : ℕ) (f : Rel T Z n) :
    eN v (n + 1) (δ T Z n f) = differential 0 bN n (eN v n f) := by
  change (ev v).compAlternatingMap
    ((differential (GZ T Z).action.toLinearMap bK n f.val).compLinearMap (r).toLinearMap) = _
  exact differential_natural 0 bN (GZ T Z).action.toLinearMap bK
    (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm)
    (r).toLinearMap (ev v) (fun x y ↦ (r).map_lie x y)
    (fun x y ↦ by
      change ev v ((GZ T Z).action (r x) y) = 0
      exact C.normalizedCompactCoefficientEvaluation_radical T Z v hv x y) f.val

/-- In top compact nilradical degree the restriction kills relative
coboundaries. -/
theorem normalizedRelativeCounitOnCompactRadical_top_boundary (v : T.V)
    (hv : ∀ x : N, T.action (r x) v = 0) (n : ℕ) (hn : n + 1 = S)
    (f : Rel T Z n) :
    eN v (n + 1) (δ T Z n f) = 0 := by
  rw [C.normalizedRelativeCounitOnCompactRadical_d T Z v hv]
  have he := topCochainPostcompose_differential_eq_zero
    (0 : N →ₗ[ℂ] Module.End ℂ Z.V) bN (fun x y ↦ (lie_skew y x).symm)
    Q.compactRadical_ad_trace_eq_zero n (Q.compactRadical_finrank_eq_degree.trans hn.symm)
    LinearMap.id (fun x y ↦ by simp) (eN v n f)
  apply AlternatingMap.ext
  intro u
  exact AlternatingMap.congr_fun he u

/-- The prescribed relative class is already detected upon restricting
its arguments to the positive compact nilradical. -/
theorem rightInduction_prescribedRelativeCounitOnCompactRadical_ne_zero
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s.re)
    (f : T ⟶ (ResK).obj (I Z)) (hf : f ≠ 0) :
    let E := C.relativeCohomologyIso_inductionCochains Z s hs hT μ v hv hcart hpos hbound
    eN v S (E.hom ((c T Z S).hom f)) ≠ 0 := by
  intro E
  let z := E.hom ((c T Z S).hom f)
  let b := C.relativeCochain_tensorEvaluation Z S z
  let U := relativeExteriorGKModule (H) (M) (L) (hP) (hi) hB (hinc) (hder) S
  let _ := U.coaction
  let _ := (GZ T Z).coaction
  let Tₗ := (restrictLieFunctor (H).incl (hinc) (hi)).obj (T₀ T)
  let _ := (tensorProduct U Tₗ hB).coaction
  let _ := (X Z).coaction
  let e := relativePairCochainHomEquiv (H) (M) (L) (hP) (hi) hB (hinc) (hder) (GZ T Z) S
  let z₀ := e.symm z
  have hbEval (w : U.V) (y : T.V) :
      b (w ⊗ₜ[ℂ] y) = tensorDualEval hB (T₀ T) (Y Z) (z₀ w) y :=
    C.relativeCochain_tensorEvaluation_tmul Z S z w y
  have hzEval (u : Fin S → P.k) :
      z.val u = z₀ (exteriorPower.ιMulti ℂ S (fun i ↦ (H).toSubmodule.mkQ (u i))) := by
    have he : e z₀ = z := e.apply_symm_apply z
    exact (congrArg (fun z' : Rel T Z S ↦ z'.val u) he).symm
  have hExterior := C.exists_radicalExteriorVector_determining_bottomCochain_at_highest
  obtain ⟨w, u, hu, _, _, h⟩ := hExterior
  have hb : b ≠ 0 := by
    intro hb
    have hz₀ : z₀ = 0 := by
      refine Hom.ext fun w' ↦ ?_
      apply (tensorDualEval hB (T₀ T) (Y Z)).injective
      refine LinearMap.ext fun y ↦ ?_
      have hvb : b (w' ⊗ₜ[ℂ] y) = 0 := DFunLike.congr_fun hb _
      refine ((hbEval w' y).symm.trans hvb).trans ?_
      exact (LinearMap.congr_fun (tensorDualEval hB (T₀ T) (Y Z)).map_zero y).symm
    have hz' : z = 0 := e.symm.injective (hz₀.trans e.symm.map_zero.symm)
    let iso := (c T Z S).toLinearEquiv.trans E.toLinearEquiv
    exact hf (iso.injective (hz'.trans iso.map_zero.symm))
  intro hz
  apply hb
  apply h T Z s hs hT μ v hv hcart hpos hbound b
  have he := AlternatingMap.congr_fun hz u
  rw [AlternatingMap.zero_apply] at he
  change Q.normalizedCoinductionCounit Z
    (tensorDualEval hB (T₀ T) (Y Z) (z.val (fun i ↦ r (u i))) v) = 0 at he
  have hzw : z.val (fun i ↦ r (u i)) = z₀ w :=
    (hzEval _).trans (congrArg z₀ hu.symm)
  have hvalue := (hbEval w v).trans (congrArg
    (fun y : (GZ T Z).V ↦ tensorDualEval hB (T₀ T) (Y Z) y v) hzw.symm)
  exact (congrArg (Q.normalizedCoinductionCounit Z) hvalue).trans he

/-- A cocycle representing the prescribed relative class has nonzero
evaluation on the positive compact nilradical. -/
theorem rightInduction_prescribedCompactCounit_cocycle_ne_zero
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s.re)
    (f : T ⟶ (ResK).obj (I Z)) (hf : f ≠ 0) :
    let A := relativePairCochainComplex (H) (M) (L) (hP) (hi) hB (hinc) (hder)
      (GZ T Z) (Q.compactLeviTangentPair_full hC hB)
    ∀ γ : A.cycles S, A.homologyπ S γ = (c T Z S).hom f →
      eN v S (A.iCycles S γ) ≠ 0 := by
  intro A γ hγ
  let E := C.relativeCohomologyIso_inductionCochains Z s hs hT μ v hv hcart hpos hbound
  have hiso := C.relativeCohomology_inductionCochains_isIso Z s hs hT μ v hv hcart hpos hbound
  let _ : IsIso (A.homologyπ S) := hiso.1
  let _ : IsIso (A.iCycles S) := hiso.2
  have hcomp : A.homologyπ S ≫ E.hom = A.iCycles S := by
    change A.homologyπ S ≫ inv (A.homologyπ S) ≫ A.iCycles S = A.iCycles S
    exact IsIso.hom_inv_id_assoc _ _
  have he : E.hom (A.homologyπ S γ) = A.iCycles S γ :=
    congrArg (fun f : A.cycles S ⟶ A.X S ↦ f γ) hcomp
  rw [← he, hγ]
  exact C.rightInduction_prescribedRelativeCounitOnCompactRadical_ne_zero T Z s hs hT μ v hv
    hcart hpos hbound f hf

local notation "Vq" => Q.u ⧸ (N).toSubmodule
local notation "R" => Q.noncompactRadicalDegree
local notation "Vdet" => (⋀[ℂ]^R Vq)

/-- The compact restriction of a nonzero prescribed relative class
determines a nonzero class in the target of the total counit after
extension by a transverse volume form. -/
theorem rightInduction_prescribedCompactCounit_nonzero_target_class
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB
      (C.tangent C.compactGrading)).re ≤ s.re)
    (f : T ⟶ (ResK).obj (I Z)) (hf : f ≠ 0) (ℓ : Vdet) (hℓ : ℓ ≠ 0)
    (J : CategoryTheory.InjectiveResolution (Q.normalizedParabolic Z)) :
    let E := C.relativeCohomologyIso_inductionCochains Z s hs hT μ v hv hcart hpos hbound
    let g := eN v S (E.hom ((c T Z S).hom f))
    let K₀ := (Q.parabolicNilradicalComplexFunctor hB).obj (Q.normalizedParabolic Z)
    let a := Q.parabolicNilradicalResolutionAugmentation hB J
    ∃ z : (K₀.cycles (S + R)).V,
      linearMap (HomologicalComplex.homologyMap a (S + R))
        (linearMap (K₀.homologyπ (S + R)) z) ≠ 0 ∧
      ∀ u : Fin S → N,
        mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection S R
          (Q.parabolicNilradicalEval hB (Q.normalizedParabolic Z) (S + R)
            (linearMap (K₀.iCycles (S + R)) z)) u ℓ = g u := by
  let E := C.relativeCohomologyIso_inductionCochains Z s hs hT μ v hv hcart hpos hbound
  let g := eN v S (E.hom ((c T Z S).hom f))
  let a := Q.parabolicNilradicalResolutionAugmentation hB J
  have hg : g ≠ 0 := C.rightInduction_prescribedRelativeCounitOnCompactRadical_ne_zero
    T Z s hs hT μ v hv hcart hpos hbound f hf
  have hmix₀ := Q.normalizedParabolic_topCohomology_mixedLift hB Z g hg ℓ hℓ
  obtain ⟨z, hz, hres⟩ := hmix₀
  letI : QuasiIso a := Q.parabolicNilradicalResolutionAugmentation_quasiIso hB J
  letI : IsIso (HomologicalComplex.homologyMap a (S + R)) := inferInstance
  refine ⟨z, fun h ↦ hz (injective_of_mono (HomologicalComplex.homologyMap a (S + R)) ?_), hres⟩
  exact h.trans (map_zero _).symm

end ClassicalFPP.BottomLayerCartan
