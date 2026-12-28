import ClassicalFPP.RightCohomologicalFiniteCoefficients
import ClassicalFPP.EigenvalueOccurrence
import ClassicalFPP.RightCoinductionCrossCoefficient
import ClassicalFPP.CompactBottomLayerRelativeGrading

noncomputable section

set_option quotPrecheck false

open CategoryTheory Module Module.End TauCeti.Comodule Langlands.RealCoveringGroups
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

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "hC" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "M" => Q.compactLieAtLeviGroup hC
local notation "H" => Q.compactLeviTangent hC
local notation "L" => Q.compactLeviTangentPair hC hB
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "res" => restrictLieFunctor (H).incl (hinc) (hi)
local notation "W" => relativeExteriorGKModule (H) (M) (L)
  (Q.compactLieAtLeviGroup_preservesBracket hC) (hi) hB (hinc) (hder)
local notation "Tₗ" T:arg => (res).obj (restrictCompact (Q.compactLiePairRestriction hC) T)
local notation "F" n:arg T:arg => tensorProduct ((W) n) (Tₗ T) hB
local notation "t" => C.tangent C.compactGrading
set_option hygiene false in
local notation "I" Z => Q.normalizedCoinduced.{u, u, u} Z

/-- The compact action on the relative exterior tensor coefficient is
the tensor product of the quotient exterior action and the restricted action. -/
theorem relativeExteriorTensor_coaction
    (T : Representations.{u} (P.compactLiePair hC)) (n : ℕ) :
    letI : TauCeti.Comodule ℂ B ((W) n).V :=
      exteriorPowerComodule (quotientAdjointComodule (H) (M) (L) (hi) hB) n
    letI := (Tₗ T).coaction
    (F n T).coaction = tensor ℂ B ((W) n).V (Tₗ T).V := by
  let cW : TauCeti.Comodule ℂ B ((W) n).V :=
    exteriorPowerComodule (quotientAdjointComodule (H) (M) (L) (hi) hB) n
  letI := cW
  letI := (Tₗ T).coaction
  have hWc : ((W) n).coaction = cW :=
    relativeExterior_coaction (H) (M) (L) (Q.compactLieAtLeviGroup_preservesBracket hC)
      (hi) hB (hinc) (hder) n
  exact (tensorProduct_coaction ((W) n) (Tₗ T) hB).trans
      (congrArg (fun d : TauCeti.Comodule ℂ B ((W) n).V ↦
        letI := d
        tensor ℂ B ((W) n).V (Tₗ T).V) hWc)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 5000 in
set_option backward.isDefEq.respectTransparency false in
/-- At every relative degree the highest possible real grading of the
exterior tensor coefficient is the sum of the compact radical trace
and the highest compact grading. The bound is strict outside the
induction degree. -/
theorem relativeExteriorTensor_grading_upper
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (s : ℂ)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re)
    (n : ℕ) :
    letI := (F n T).coaction
    let A : Module.End ℂ (F n T).V := coactComponent (tangentFunctional B t)
    (⨆ z : ℂ, A.eigenspace z) = ⊤ ∧
      (∀ z : ℂ, s.re < z.re → A.eigenspace z = ⊥) ∧
      (∀ z : ℂ, s.re ≤ z.re → n ≠ Q.degree → A.eigenspace z = ⊥) := by
  classical
  let _ := (F n T).coaction
  let cW : TauCeti.Comodule ℂ B ((W) n).V :=
    exteriorPowerComodule (quotientAdjointComodule (H) (M) (L) (hi) hB) n
  letI := cW
  letI := (Tₗ T).coaction
  let AW : Module.End ℂ ((W) n).V := coactComponent (tangentFunctional B t)
  let AT : Module.End ℂ (Tₗ T).V := coactComponent (tangentFunctional B t)
  let AF : Module.End ℂ (F n T).V := coactComponent (tangentFunctional B t)
  have hFc : (F n T).coaction = tensor ℂ B ((W) n).V (Tₗ T).V :=
    C.relativeExteriorTensor_coaction T n
  have hAF := congrArg (fun d : TauCeti.Comodule ℂ B (F n T).V ↦
    letI := d
    (coactComponent (tangentFunctional B t) : Module.End ℂ (F n T).V)) hFc
  have ht : (M).inclusion t = Q.compactGradingElement :=
    Subtype.ext ((DFunLike.congr_fun (Q.compactLieAtLeviGroup_inclusion hC) t).trans
      C.ambient_inclusion_tangent_compactGrading)
  have ht' : (H).incl ((L).inclusion t) = Q.compactGradingElement := by
    rw [← ht]
    exact DFunLike.congr_fun (hinc) t
  obtain ⟨hW, _, hWupper, hWtop⟩ := Q.compactLeviQuotientExterior_grading_bounds hC hB t ht n
  obtain ⟨hTdiag, _, hTupper⟩ := C.compactType_grading_of_highestWeight T hT μ v hv hcart hpos
  have hAT : T.action Q.compactGradingElement = AT := by
    rw [← ht']
    exact (Tₗ T).differential t
  rw [hAT] at hTdiag hTupper
  obtain ⟨J, b, x, hb⟩ := exists_eigenbasis_of_iSup_eq_top AW hW
  obtain ⟨K, c, y, hc⟩ := exists_eigenbasis_of_iSup_eq_top AT hTdiag
  let E := b.tensorProduct c
  let w : J × K → ℂ := fun i ↦ x i.1 + y i.2
  have hw (i : J × K) : AF (E i) = w i • E i := by
    obtain ⟨j, k⟩ := i
    rw [show E (j, k) = b j ⊗ₜ[ℂ] c k from Basis.tensorProduct_apply' b c (j, k)]
    refine (LinearMap.congr_fun hAF (b j ⊗ₜ[ℂ] c k)).trans ?_
    refine (differential_tensor (V := ((W) n).V) («W» := (Tₗ T).V) t (b j) (c k)).trans ?_
    change AW (b j) ⊗ₜ[ℂ] c k + b j ⊗ₜ[ℂ] AT (c k) = _
    simp only [hb, hc, w, TensorProduct.smul_tmul', TensorProduct.tmul_smul, add_smul]
  letI : FiniteDimensional ℂ (Tₗ T).V := inferInstanceAs (FiniteDimensional ℂ T.V)
  letI : FiniteDimensional ℂ ((W) n).V :=
    Module.Finite.of_basis ((Module.finBasis ℂ (P.k ⧸ (H).toSubmodule)).exteriorPower n)
  letI : Fintype J := FiniteDimensional.fintypeBasisIndex b
  letI : Fintype K := FiniteDimensional.fintypeBasisIndex c
  have hdiag : (⨆ z : ℂ, AF.eigenspace z) = ⊤ := by
    rw [eq_toLin_diagonal_of_eigenbasis AF E w hw]
    exact Matrix.iSup_eigenspace_toLin_diagonal_eq_top w E
  have he (z : ℂ) (h : AF.eigenspace z ≠ ⊥) : ∃ j k, x j + y k = z := by
    have hz' : AF.HasEigenvalue z := h
    rw [eq_toLin_diagonal_of_eigenbasis AF E w hw] at hz'
    obtain ⟨⟨j, k⟩, hjk⟩ := (hasEigenvalue_toLin_diagonal_iff w E).mp hz'
    exact ⟨j, k, hjk⟩
  have hy (k : K) : (y k).re ≤ (μ C.compactGrading).re := by
    apply le_of_not_gt
    intro h
    exact c.ne_zero k ((Submodule.mem_bot ℂ).mp
      (hTupper _ h ▸ mem_eigenspace_iff.mpr (hc k)))
  refine ⟨hdiag, ?_, ?_⟩
  · intro z hz
    by_contra h
    obtain ⟨j, k, hjk⟩ := he z h
    have hx : (x j).re ≤ (Q.compactRadicalTrace hC hB t).re := by
      apply le_of_not_gt
      intro h
      exact b.ne_zero j ((Submodule.mem_bot ℂ).mp
        (hWupper _ h ▸ mem_eigenspace_iff.mpr (hb j)))
    rw [← hjk, Complex.add_re] at hz
    linarith [hy k]
  · intro z hz hn
    by_contra h
    obtain ⟨j, k, hjk⟩ := he z h
    rw [← hjk, Complex.add_re] at hz
    have hx : (Q.compactRadicalTrace hC hB t).re ≤ (x j).re := by linarith [hy k]
    exact b.ne_zero j ((Submodule.mem_bot ℂ).mp
      (hWtop _ hx hn ▸ mem_eigenspace_iff.mpr (hb j)))

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the sum of the compact highest grading and the compact radical trace
is at most the inducing grading, the values of a relative cochain lie
in the inducing generators of the normalized coinduced module. -/
theorem relativeCochain_factor_through_normalizedGenerators
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re)
    (n : ℕ) :
    letI := (F n T).coaction
    letI := (I Z).coaction
    ∀ f : Hom ℂ B (F n T).V (I Z).V,
      let j := compactLieInducedGenerator Q.oppositeParabolic
        ((Q.normalizedLevi Z).action.comp Q.oppositeLeviProjection)
      f.toLinearMap = (linearMap (Q.normalizedOppositeToCoinduced Z)).comp
        (j.comp ((Q.normalizedCoinductionCounit Z).comp f.toLinearMap)) := by
  let _ := (F n T).coaction
  let _ := (I Z).coaction
  intro f
  obtain ⟨hdiag, hmax, _⟩ :=
    C.relativeExteriorTensor_grading_upper T hT μ v hv hcart hpos s hbound n
  let AF : Module.End ℂ (F n T).V := coactComponent (tangentFunctional B t)
  refine Q.normalizedCoinduced_factor_lowest_of_grading_bound Z t
    C.ambient_inclusion_tangent_compactGrading s hs AF hdiag hmax f.toLinearMap ?_
  intro x
  have h := differential_natural t f x
  change coactComponent (tangentFunctional B t) (f x) = f (AF x) at h
  rw [← (I Z).differential t, C.ambient_inclusion_tangent_compactGrading] at h
  exact h.symm


local notation "ResK" => restrictLieFunctor P.k.incl
  (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC)

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- No compact type of the bottom-layer grading occurs in a right
cohomological induction degree different from the compact radical
dimension. -/
theorem rightInduction_compactHom_eq_zero_outside_middle_at_grading
    (Z : Representations.{u} Q.leviPair)
    (s : ℂ) (hs : ∀ z, (Q.normalizedLevi Z).action Q.gradingInLevi z = s • z)
    (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
    (hT : T.IsIrreducible) (μ : C.Weight) (v : T.V) (hv : v ≠ 0)
    (hcart : ∀ A : D.h, T.action (A : P.k) v = μ A • v)
    (hpos : ∀ x : positiveRootSubalgebra D.h D.positiveElement, T.action (x : P.k) v = 0)
    (hbound : (μ C.compactGrading).re + (Q.compactRadicalTrace hC hB t).re ≤ s.re)
    (n : ℕ) (hn : n ≠ Q.degree)
    (f : T ⟶ (ResK).obj (Q.rightCohomologicalInduction n Z)) : f = 0 := by
  by_contra hf
  obtain ⟨q, hq⟩ := Q.exists_compactCoefficient_of_rightCohomologicalInduction hC hB T Z
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive n f hf
  letI := (F n T).coaction
  letI := (I Z).coaction
  let A : Module.End ℂ (F n T).V := coactComponent (tangentFunctional B t)
  let B' : Module.End ℂ (I Z).V := coactComponent (tangentFunctional B t)
  obtain ⟨hspan, _, hmax⟩ := C.relativeExteriorTensor_grading_upper
    T hT μ v hv hcart hpos s hbound n
  obtain ⟨a, x, hx, hAx, hqx⟩ :=
    exists_eigenvector_not_killed A q.toLinearMap hspan hq
  have ha : a.re < s.re := by
    by_contra! h
    have he : x ∈ A.eigenspace a := Module.End.mem_eigenspace_iff.mpr hAx
    exact hx ((Submodule.mem_bot ℂ).mp (hmax a h hn ▸ he))
  have he : q x ∈ B'.eigenspace a := by
    apply Module.End.mem_eigenspace_iff.mpr
    have h := differential_natural t q x
    change B' (q x) = q (A x) at h
    rw [h, hAx, map_smul]
  have hlo := (Q.normalizedCoinduced_lowest_grading Z t
    C.ambient_inclusion_tangent_compactGrading s hs).2.1
  exact hqx ((Submodule.mem_bot ℂ).mp (hlo a ha ▸ he))

end ClassicalFPP.BottomLayerCartan
