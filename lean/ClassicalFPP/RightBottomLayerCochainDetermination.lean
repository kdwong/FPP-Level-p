import ClassicalFPP.RightBottomLayerCompactCoinvariantCochain
import ClassicalFPP.CompactQuotientLeviType

noncomputable section

-- Omit large cochain types only from the optional library-suggestion statistics.
run_cmd Lean.modifyEnv fun env ↦
  (["exists_radicalExteriorVector_determining_bottomCochain_at_highest",
    "exists_exteriorVector_determining_bottomCochain_at_highest"] : List String).foldl (fun env name ↦
      Lean.LibrarySuggestions.nameDenyListExt.addEntry env name) env

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Module Module.End TauCeti.Comodule Langlands.RealCoveringGroups WithConv
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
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
local notation "W" => relativeExteriorGKModule (H) (M) (L) (hP) (hi) hB (hinc) (hder) Q.degree
local notation "t" => C.tangent C.compactGrading
set_option hygiene false in
local notation:max "X" Z:arg => Q.normalizedCoinduced.{u, u, u} Z
local notation:max "T₀" T:arg => restrictCompact (Q.compactLiePairRestriction hC) T
local notation:max "Tₗ" T:arg => (restrictLieFunctor (H).incl (hinc) (hi)).obj (T₀ T)
local notation:max "F" T:arg => tensorProduct (W) (Tₗ T) hB

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 6500 in
set_option backward.isDefEq.respectTransparency false in
/-- A single nonzero exterior vector, independent of the compact type
and the inducing module, suffices to determine the relative cochains
at the bottom-layer grading by the normalized inducing counit. -/
private theorem exists_radicalExteriorVector_determining_bottomCochain :
    ∃ (w : (W).V) (u : Fin Q.degree → P.k.comap Q.u.incl),
      w = exteriorPower.ιMulti ℂ Q.degree
        (fun i ↦ (H).toSubmodule.mkQ (Q.compactRadicalCompactIncl (u i))) ∧
      w ≠ 0 ∧ (∀ k : B →ₐ[ℂ] ℂ, ∃ c : ℂ, c ≠ 0 ∧ atPoint k (W).coaction w = c • w) ∧
      ∀ (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
        (Z : Representations.{u} Q.leviPair)
        (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
        (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
        (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
        (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0),
      (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re →
      letI := (F T).coaction
      letI := (X Z).coaction
      ∀ f : Hom ℂ B (F T).V (X Z).V,
        (∀ y : T.V, Q.normalizedCoinductionCounit Z (f (w ⊗ₜ[ℂ] y)) = 0) → f = 0 := by
  classical
  let _ := (W).coaction
  let AW : Module.End ℂ (W).V := coactComponent (tangentFunctional B t)
  have ht : (M).inclusion t = Q.compactGradingElement :=
    Subtype.ext ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans
      C.ambient_inclusion_tangent_compactGrading)
  have ht' : (H).incl ((L).inclusion t) = Q.compactGradingElement := by
    rw [← ht]
    exact DFunLike.congr_fun (hinc) t
  have hTopBasis :=
    Q.compactLeviQuotientExterior_exists_topGradeBasis_with_radical_tuple hC hB t ht
  obtain ⟨J, b, a, j₀, hb₀, htopValue, hstrict, u, hu⟩ := hTopBasis
  have hAW := congrArg (fun d : TauCeti.Comodule ℂ B (W).V ↦
    letI := d
    (coactComponent (tangentFunctional B t) : Module.End ℂ (W).V))
    (relativeExterior_coaction (H) (M) (L) (hP) (hi) hB (hinc) (hder) Q.degree)
  have hb (j : J) : AW (b j) = a j • b j :=
    (LinearMap.congr_fun hAW (b j)).trans (hb₀ j)
  letI : FiniteDimensional ℂ (W).V :=
    Module.Finite.of_basis ((Module.finBasis ℂ (P.k ⧸ (H).toSubmodule)).exteriorPower Q.degree)
  letI : Fintype J := FiniteDimensional.fintypeBasisIndex (show Basis J ℂ (W).V from b)
  have htop : AW.eigenspace (a j₀) = ℂ ∙ b j₀ := by
    refine eigenspace_eq_span_of_unique_eigenbasis_weight AW b a hb j₀ ?_
    intro j hj
    by_contra hne
    exact (ne_of_lt (hstrict j hne)) (congrArg Complex.re (hj.trans htopValue))
  have hfix (k : B →ₐ[ℂ] ℂ) : atPoint k (L).adjoint ((L).inclusion t) = (L).inclusion t := by
    apply Subtype.ext
    refine (atPoint_natural k (H).incl.toLinearMap (hi) ((L).inclusion t)).symm.trans ?_
    change atPoint k (M).adjoint ((H).incl ((L).inclusion t)) = (H).incl ((L).inclusion t)
    rw [ht']
    apply Subtype.ext
    refine (atPoint_natural k P.k.incl.toLinearMap (Q.compactLieAtLeviGroup_adjoint hC)
      Q.compactGradingElement).symm.trans ?_
    change LinearMap.tensorComponent k.toLinearMap
      (Q.ambientPair.adjoint.coact (Q.grading : ℂ ⊗[ℝ] g₀)) = (Q.grading : ℂ ⊗[ℝ] g₀)
    rw [Q.compactLevi_fixes_grading, LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply,
      map_one, one_smul]
  have hw (k : B →ₐ[ℂ] ℂ) : ∃ c : ℂ, c ≠ 0 ∧ atPoint k (W).coaction (b j₀) = c • b j₀ := by
    have h := (W).atPoint_action k ((L).inclusion t) (b j₀)
    have hA : (W).action ((L).inclusion t) = AW := (W).differential t
    rw [hfix, hA] at h
    have he : atPoint k (W).coaction (b j₀) ∈ AW.eigenspace (a j₀) :=
      mem_eigenspace_iff.mpr (h.symm.trans
        ((congrArg (atPoint k (W).coaction) (hb j₀)).trans (map_smul _ _ _)))
    rw [htop] at he
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp he
    refine ⟨c, ?_, hc.symm⟩
    intro hc₀
    have hz : atPoint k (W).coaction (b j₀) = 0 := by rw [← hc, hc₀, zero_smul]
    let k₀ : WithConv (B →ₐ[ℂ] ℂ) := toConv k
    have hinv := congrArg (atPoint (k₀⁻¹).ofConv (W).coaction) hz
    change atPoint (k₀⁻¹).ofConv (W).coaction (atPoint k₀.ofConv (W).coaction (b j₀)) = _ at hinv
    rw [← atPoint_convMul, inv_mul_cancel, atPoint_convOne, map_zero] at hinv
    exact b.ne_zero j₀ hinv
  refine ⟨b j₀, u, hu, b.ne_zero j₀, hw, ?_⟩
  intro T _ Z s hs hT μ v hv hcart hpos hbound
  let _ := (F T).coaction
  let _ := (X Z).coaction
  let _ := (Tₗ T).coaction
  refine fun f hf ↦ ?_
  let AT : Module.End ℂ T.V := T.action Q.compactGradingElement
  have hAT : AT = coactComponent (tangentFunctional B t) («M» := (Tₗ T).V) := by
    change T.action Q.compactGradingElement = _
    rw [← ht']
    exact (Tₗ T).differential t
  have hTypeBounds := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  obtain ⟨hTdiag, _, hTupper⟩ := hTypeBounds
  obtain ⟨I, c, d, hc⟩ := exists_eigenbasis_of_iSup_eq_top AT hTdiag
  have hlow := (Q.normalizedCoinduced_lowest_grading Z t
    C.ambient_inclusion_tangent_compactGrading s hs).2.1
  have hzero (j : J) (i : I) : f (b j ⊗ₜ[ℂ] c i) = 0 := by
    by_cases hj : j = j₀
    · subst j
      have he := LinearMap.congr_fun
        (C.relativeCochain_factor_through_normalizedGenerators Z s hs T hT μ v hv
          hcart hpos hbound Q.degree f) (b j₀ ⊗ₜ[ℂ] c i)
      change f (b j₀ ⊗ₜ[ℂ] c i) =
        linearMap (Q.normalizedOppositeToCoinduced Z)
          (compactLieInducedGenerator Q.oppositeParabolic
            ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
              (Q.normalizedCoinductionCounit Z (f (b j₀ ⊗ₜ[ℂ] c i)))) at he
      rw [hf, map_zero, map_zero] at he
      exact he
    · have hd : (d i).re ≤ (μ C.compactGrading).re := by
        apply le_of_not_gt
        intro h
        exact c.ne_zero i ((Submodule.mem_bot ℂ).mp
          (hTupper _ h ▸ mem_eigenspace_iff.mpr (hc i)))
      have ha := hstrict j hj
      have hlt : (a j + d i).re < s.re := by rw [Complex.add_re]; linarith
      exact tensor_evaluation_eq_zero_of_grading_lt
        (V₁ := (W).V) (V₂ := (Tₗ T).V) (V₃ := (X Z).V) t s (a j) (d i)
        hlow (b j) (c i) (hb j) ((LinearMap.congr_fun hAT (c i)).symm.trans (hc i)) hlt
          (homAlongCoaction (b := (X Z).coaction)
            (tensorProduct_coaction (W) (Tₗ T) hB) rfl f)
  apply Hom.ext
  intro x
  have hmap : f.toLinearMap = 0 := by
    apply (b.tensorProduct c).ext
    rintro ⟨j, i⟩
    rw [Basis.tensorProduct_apply' b c (j, i), LinearMap.zero_apply]
    exact hzero j i
  exact LinearMap.congr_fun hmap x

set_option maxHeartbeats 3400000 in
set_option maxRecDepth 6000 in
set_option backward.isDefEq.respectTransparency false in
/-- At the bottom-layer grading, the cochain is determined by the
counit on the exterior generator tensored with the specified compact
highest vector. -/
theorem exists_radicalExteriorVector_determining_bottomCochain_at_highest :
    ∃ (w : (W).V) (u : Fin Q.degree → P.k.comap Q.u.incl),
      w = exteriorPower.ιMulti ℂ Q.degree
        (fun i ↦ (H).toSubmodule.mkQ (Q.compactRadicalCompactIncl (u i))) ∧ w ≠ 0 ∧
      (∀ k : B →ₐ[ℂ] ℂ, ∃ c : ℂ, c ≠ 0 ∧ atPoint k (W).coaction w = c • w) ∧
      ∀ (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
        (Z : Representations.{u} Q.leviPair)
        (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
        (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
        (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
        (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0),
      (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re →
      letI := (F T).coaction
      letI := (X Z).coaction
      ∀ f : Hom ℂ B (F T).V (X Z).V,
        Q.normalizedCoinductionCounit Z (f (w ⊗ₜ[ℂ] v)) = 0 → f = 0 := by
  have hRadicalTuple := C.exists_radicalExteriorVector_determining_bottomCochain
  obtain ⟨w, u, hu, hw, hchar, heval⟩ := hRadicalTuple
  refine ⟨w, u, hu, hw, hchar, ?_⟩
  intro T _ Z s hs hT μ v hv hcart hpos hbound
  let _ := (W).coaction
  let _ := (F T).coaction
  let _ := (Tₗ T).coaction
  let _ := (X Z).coaction
  refine fun f hf ↦ ?_
  let OT := Q.compactOppositeTypeCoefficient hC hB T
  let QT := Q.CompactOppositeNilradicalCoinvariants hC hB OT
  let cq := Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
  let _ := cq
  let _ : TauCeti.Comodule ℂ B T.V := OT.coaction
  let p := Q.compactType_nilradicalProjection hC hB T
  have hps : Function.Surjective p := Submodule.mkQ_surjective _
  have hFactorCochain := C.relativeCochain_tensorEvaluation_factors_through_compactCoinvariants
    T Z s hs hT μ v hv hcart hpos hbound Q.degree f w
  obtain ⟨g, hg⟩ := hFactorCochain
  change ∀ y : T.V, g (p y) = f (w ⊗ₜ[ℂ] y) at hg
  have hfv : f (w ⊗ₜ[ℂ] v) = 0 := by
    have h := LinearMap.congr_fun
      (C.relativeCochain_factor_through_normalizedGenerators Z s hs T hT μ v hv
        hcart hpos hbound Q.degree f) (w ⊗ₜ[ℂ] v)
    change f (w ⊗ₜ[ℂ] v) =
      linearMap (Q.normalizedOppositeToCoinduced Z) (compactLieInducedGenerator
        Q.oppositeParabolic ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
          (Q.normalizedCoinductionCounit Z (f (w ⊗ₜ[ℂ] v)))) at h
    rw [hf, map_zero, map_zero] at h
    exact h
  have hgrade : Q.compactGradingElement = (C.compactGrading : P.k) := by
    apply Subtype.ext
    exact (congrArg Subtype.val C.grading_eq).symm.trans (C.include_eq C.compactGrading)
  have hvgrade : T.action Q.compactGradingElement v = μ C.compactGrading • v :=
    (congrArg (fun x ↦ T.action x v) hgrade).trans (hcart C.compactGrading)
  have hOtherBounds := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  obtain ⟨hdiag, hne, hmax⟩ := hOtherBounds
  have hsimple := Q.compactType_nilradicalCoinvariants_simple_of_grading
    hC hB T C.ambientConnected hT (μ C.compactGrading) hdiag hmax hne
  have hpv : p v ≠ 0 := Q.compactType_nilradicalProjection_ne_zero_of_maximal
    hC hB T (μ C.compactGrading) hdiag hmax v hv hvgrade
  let N : TauCeti.Subcomodule ℂ B QT := subcomoduleOfAlgebraicPoints hB cq (LinearMap.ker g) (by
    intro k y hy
    obtain ⟨y₀, rfl⟩ := hps y
    obtain ⟨a, ha, hwk⟩ := hchar k
    have he := atPoint_natural k p.toLinearMap p.map_coact y₀
    change atPoint k cq (p y₀) = p (atPoint k OT.coaction y₀) at he
    have hot : OT.coaction = (Tₗ T).coaction :=
      (inflate_coaction (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
        (Q.compactOppositeParabolicPair_inclusion hC hB)
        (Q.compactOppositeParabolicPair_adjoint hC hB) (T₀ T)).trans
          (inflate_coaction (H).incl (hinc) (hi) (T₀ T)).symm
    have he' := he.trans (congrArg p.toLinearMap
      (congrArg (fun d : TauCeti.Comodule ℂ B T.V ↦ atPoint k d y₀) hot))
    let _ := (Tₗ T).coaction
    have h := atPoint_natural k f.toLinearMap f.map_coact (w ⊗ₜ[ℂ] y₀)
    change atPoint k (X Z).coaction (f (w ⊗ₜ[ℂ] y₀)) =
      f (atPoint k (F T).coaction (w ⊗ₜ[ℂ] y₀)) at h
    have hstep : atPoint k (F T).coaction (w ⊗ₜ[ℂ] y₀) =
        a • (w ⊗ₜ[ℂ] atPoint k (Tₗ T).coaction y₀) := by
      rw [tensorProduct_coaction]
      exact (atPoint_tensor k (W).coaction (Tₗ T).coaction w y₀).trans
        (congrArg (fun z : (W).V ↦ z ⊗ₜ[ℂ] atPoint k (Tₗ T).coaction y₀) hwk)
    have hmap := h.trans ((congrArg f.toLinearMap hstep).trans (map_smul f.toLinearMap a _))
    have hzero : f (w ⊗ₜ[ℂ] y₀) = 0 := (hg y₀).symm.trans (LinearMap.mem_ker.mp hy)
    have hz := hmap.symm.trans ((congrArg (atPoint k (X Z).coaction) hzero).trans (map_zero _))
    exact LinearMap.mem_ker.mpr ((congrArg g he').trans
      ((hg _).trans ((smul_eq_zero.mp hz).resolve_left ha))))
  have hmem : p v ∈ N := LinearMap.mem_ker.mpr ((hg v).trans hfv)
  have htop : N = ⊤ := (hsimple.2 N).resolve_left fun h ↦
    hpv (TauCeti.Subcomodule.mem_bot.mp (h ▸ hmem))
  apply heval T Z s hs hT μ v hv hcart hpos hbound f
  intro y
  rw [← hg]
  have hz : p y ∈ N := htop.symm ▸ TauCeti.Subcomodule.mem_top _
  rw [show g (p y) = 0 from LinearMap.mem_ker.mp hz, map_zero]

set_option maxHeartbeats 1200000 in
/-- At the bottom-layer grading, the cochain is determined by the
counit on the exterior generator tensored with the specified compact
highest vector. -/
theorem exists_exteriorVector_determining_bottomCochain_at_highest :
    ∃ w : (W).V, w ≠ 0 ∧
      (∀ k : B →ₐ[ℂ] ℂ, ∃ c : ℂ, c ≠ 0 ∧ atPoint k (W).coaction w = c • w) ∧
      ∀ (T : Representations.{u} K) [FiniteDimensional ℂ T.V]
        (Z : Representations.{u} Q.leviPair)
        (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
        (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
        (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
        (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0),
      (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re →
      letI := (F T).coaction
      letI := (X Z).coaction
      ∀ f : Hom ℂ B (F T).V (X Z).V,
        Q.normalizedCoinductionCounit Z (f (w ⊗ₜ[ℂ] v)) = 0 → f = 0 := by
  have hRadicalHighest := C.exists_radicalExteriorVector_determining_bottomCochain_at_highest
  obtain ⟨w, _, _, hw, hchar, h⟩ := hRadicalHighest
  exact ⟨w, hw, hchar, h⟩

end ClassicalFPP.BottomLayerCartan
