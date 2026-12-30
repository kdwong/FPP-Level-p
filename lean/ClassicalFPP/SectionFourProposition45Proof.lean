import Batteries.Tactic.OpenPrivate
import SharedGK.Modules.Basic
import ClassicalFPP.SectionFourProposition45ActualTransfer

/-! Proposition 4.5 for the bounded central datum.
The proof follows `docs/knowledge/proposition45-proof-draft.md` and
uses the stated algebraic Knapp--Stein and positive Langlands inputs. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open private centralDual_preserves_real_gap from ClassicalFPP.SectionFourProposition45DualCharacter

set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

section Proposition45

variable {m : ℕ}
local notation "n" => m + 1
local notation "P" => originalSymplecticCartanPair n
local notation "D" => originalNativeCompactWeightData n
local notation "A" => compactSymplecticCoordinateAlgebra n
open Representations

private theorem proposition45_exterior_eq_zero (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0) :
    positiveIndices μ = ∅ ∧ negativeIndices μ = ∅ := by
  constructor <;> apply Finset.eq_empty_iff_forall_notMem.mpr
  · intro i hi
    have hpos := (Finset.mem_filter.mp hi).2
    have hz := congrFun h i
    change centralContentValue (signedContent μ i) = 0 at hz
    rw [centralContentValue, if_pos hpos] at hz
    linarith
  · intro i hi
    have hneg : signedContent μ i < -1 / 2 := (Finset.mem_filter.mp hi).2
    have hz := congrFun h i
    have hnot : ¬ 1 / 2 < signedContent μ i := not_lt.mpr (hneg.le.trans (by norm_num))
    change centralContentValue (signedContent μ i) = 0 at hz
    rw [centralContentValue, if_neg hnot, if_pos hneg] at hz
    linarith

private theorem proposition45_whole_rank (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0) : centralRank μ = n := by
  obtain ⟨h_pos, h_neg⟩ := proposition45_exterior_eq_zero μ h
  simp [centralRank, h_pos, h_neg]

private theorem proposition45_whole_index (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0) (i : Fin (centralRank μ)) :
    centralIndex μ i = Fin.cast (proposition45_whole_rank μ h) i := by
  obtain ⟨h_pos, _⟩ := proposition45_exterior_eq_zero μ h
  apply Fin.ext
  simp [centralIndex, h_pos]

private theorem proposition45_whole_central (μ : Fin n → ℤ)
    (h : centralContentValue ∘ signedContent μ = 0)
    (i : Fin (centralRank μ)) :
    centralWeight μ i = μ (Fin.cast (proposition45_whole_rank μ h) i) := by
  obtain ⟨h_pos, h_neg⟩ := proposition45_exterior_eq_zero μ h
  simp [centralWeight, h_pos, h_neg, proposition45_whole_index μ h]

private theorem signDetectingWeight_cast {r₁ r₂ : ℕ} (s j b : ℕ)
    (e : r₁ = r₂) (i : Fin r₂) :
    signDetectingWeight s j b i = signDetectingWeight s j b (Fin.cast e.symm i) := by
  cases e
  rfl

private theorem proposition45_whole_ambient_direct (μ : Fin n → ℤ)
    (hc : centralContentValue ∘ signedContent μ = 0)
    (hne : centralWeight μ ≠ dualWeight (centralWeight μ))
    {τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ (centralWeight μ) τ₀) :
    Classical.choose hA = fun i ↦ τ₀ (Fin.cast (proposition45_whole_rank μ hc).symm i) := by
  funext i
  rcases (Classical.choose_spec hA).2.2.1 with h | h
  · have hi := h.2 (Fin.cast (proposition45_whole_rank μ hc).symm i)
    simp only [proposition45_whole_central μ hc, proposition45_whole_index μ hc,
      Fin.cast_cast, Fin.cast_eq_self] at hi
    omega
  · exact (hne h.1).elim

private theorem proposition45_whole_ambient_reflected (μ : Fin n → ℤ)
    (hc : centralContentValue ∘ signedContent μ = 0)
    (hne : dualWeight (centralWeight μ) ≠ centralWeight μ)
    {τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ (dualWeight (centralWeight μ)) τ₀) :
    Classical.choose hA = fun i ↦ -(τ₀ (Fin.cast (proposition45_whole_rank μ hc).symm i).rev) := by
  funext i
  let a := (Fin.cast (proposition45_whole_rank μ hc).symm i).rev
  rcases (Classical.choose_spec hA).2.2.1 with h | h
  · exact (hne h.1).elim
  · have ha : Fin.cast (proposition45_whole_rank μ hc) a.rev = i := by simp [a]
    have hi := h.2 a
    rw [dualWeight, proposition45_whole_central μ hc, proposition45_whole_index μ hc, ha] at hi
    change Classical.choose hA i = -(τ₀ a)
    omega

/-- The moving ray of the prescribed central quotient and the ambient
first noncompact level. The central module and its two compact types
are fixed before the existential quantifiers over the ray and its maps. -/
def Proposition45Detection (μ : Fin n → ℤ)
    {X : HC.{0} (splitSymplecticPresentation n).pair}
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation n) X) (η τ₀ : Fin (centralRank μ) → ℤ)
    {r : ℕ} (Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (δ τ : CompactType (compactSymplecticCoordinateAlgebra r))
    (start : MovingSignInitialQuotient Y) : Prop :=
  ∃ hA : SignAmbientOccurrence μ η τ₀, MovingSignRayFrom start δ τ ∧
    SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation n) D X)

variable (μ : Fin (m + 1) → ℤ) (hμ : Antitone μ)
  (X : HC.{0} (splitSymplecticPresentation (m + 1)).pair)
  (δ : CompactType (compactSymplecticCoordinateAlgebra (m + 1))) (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).IsIrreducible)
  (hδ : (originalNativeCompactWeightData (m + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X).coaction δ)
  (hwt : (originalNativeCompactWeightData (m + 1)).IsHighestWeight δ (originalNativeCompactWeight (m + 1) (fun i ↦ (μ i : ℂ))))
  (h23 : ∀ r : ℕ, ABPTV.Theorem23Statement (originalSymplecticCartanPair r))

local notation "I_f" hf =>
  originalContentBottomLayerInput n μ hμ hf X δ hX hδ hwt
local notation "Z_f" hf => ABPTV.BottomLayerInput.selectedLevi (I_f hf) (h23 n)
set_option quotPrecheck false in
local notation "Ψ" hf => (Z_f hf).parameter + (originalContentParabolic n μ hμ hf).rhoU
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Proposition 4.3 bounds the fine character before restriction to the central factor. -/
private theorem proposition45_half_bound
    {m : ℕ} (μ : Fin (Nat.succ m) → ℤ) (hμ : Antitone μ)
    (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m)))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
    (hwt : (originalNativeCompactWeightData (Nat.succ m)).IsHighestWeight δ
      (originalNativeCompactWeight (Nat.succ m) (fun i ↦ (μ i : ℂ))))
    (h23 : ∀ rank : ℕ, ABPTV.Theorem23Statement (originalSymplecticCartanPair rank))
    (hf : signedContent μ ≠ 0)
    (hu : @Proposition43UnitaryInputs (Nat.succ m) μ hμ X δ hX hδ hwt (h23 (Nat.succ m)) hf)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
    (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X, v ≠ 0 → 0 < (H.toForm v v).re)
    (Λ : Module.Dual ℂ (originalNativeFullCartan (Nat.succ m)))
    (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (Nat.succ m) μ hμ).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).im = 0)
    {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
    (hgap : ∀ i, |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis (Nat.succ m)).repr Λ i).re|) :
    ∀ i, |signedContent μ i| = 1 / 2 → |((originalNativeFullWeightBasis (Nat.succ m)).repr ((ABPTV.BottomLayerInput.selectedLevi
        (originalContentBottomLayerInput (Nat.succ m) μ hμ hf X δ hX hδ hwt) (h23 (Nat.succ m))).parameter + (originalContentParabolic (Nat.succ m) μ hμ hf).rhoU) i).re| ≤ ℓ := by
  let c := signedContent μ
  let F := contentChainGrading c
  let hm := contentChainGrading_monotone c
  let ho := contentChainGrading_odd c
  let hs := contentChainTransform_ne_zero c hf
  let I := contentTransformBottomLayerInput (Nat.succ m) μ hμ F hm ho hs X δ hX hδ hwt
  let Iraw := contentTransformBottomLayerInput (Nat.succ m) μ hμ id monotone_id (fun _ ↦ rfl) hf X δ hX hδ hwt
  let Z := (originalContentBottomLayerInput (Nat.succ m) μ hμ hf X δ hX hδ hwt).selectedLevi (h23 (Nat.succ m))
  have hw : 1 < h - ℓ := lt_sub_iff_add_lt.mpr ((add_comm 1 ℓ).trans_lt hwidth)
  exact contentChain_half_content_bound μ hμ hf X δ hX hδ hwt (h23 (Nat.succ m))
    Z I rfl rfl Iraw rfl H hH hpos Λ hΛ hΛreal hu.1 hu.2 hℓ hw hgap

local notation "c" => centralContentValue ∘ signedContent μ
local notation "r" => Finset.card (contentLevelIndexSet c 0)
local notation "d₀" => c ∘ Equiv.symm (zeroContentProductAxes c) ∘ Sum.inr
local notation "hd₀" => zeroContentProductAxes_zero_grading c
local notation "I_c" hc => centralContentBottomLayerInput n μ hμ hc X δ hX hδ hwt
local notation "η" => centralContentFactorWeight μ
local notation "hη" => centralContentFactorWeight_antitone μ hμ
local notation "Dᵣ" => originalNativeCompactWeightData r
local notation "ωᵣ" => originalNativeCompactWeight r
local notation "Xᵈ" => centralDualObject n X
local notation "δᵈ" => centralDualCompactType δ
local notation "μᵈ" => dualWeight μ
local notation "hμᵈ" => dualWeight_antitone μ hμ
local notation "hXᵈ" => centralDualObject_irreducible n X hX
local notation "hδᵈ" => centralDualHC_lowest n X δ hδ
local notation "hwtᵈ" => centralDualCompact_highest_integral n δ μ hwt

variable (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (m + 1)) X) (hH : H.Nondegenerate)
  (hpos : ∀ v ∈ ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) (originalNativeCompactWeightData (m + 1)) X, v ≠ 0 → 0 < (H.toForm v v).re)
  (Λ : Module.Dual ℂ (originalNativeFullCartan (m + 1)))
  (hΛ : HasInfinitesimalCharacter X.obj.lieAction ((originalLowestPositiveCartan (m + 1) μ hμ).centralCharacter Λ))
  (hΛreal : ∀ i, ((originalNativeFullWeightBasis (m + 1)).repr Λ i).im = 0)
  {ℓ h : ℝ} (hℓ : 0 ≤ ℓ) (hwidth : ℓ + 1 < h)
  (hgap : ∀ i, |((originalNativeFullWeightBasis (m + 1)).repr Λ i).re| ≤ ℓ ∨
    h ≤ |((originalNativeFullWeightBasis (m + 1)).repr Λ i).re|)
  (hu : ∀ hf : signedContent μ ≠ 0,
    @Proposition43UnitaryInputs (m + 1) μ hμ X δ hX hδ hwt (h23 (m + 1)) hf)

set_option maxHeartbeats 650000 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu in
/-- The half-content estimate for the whole central module in either
orientation, obtained for the selected inducing modules. -/
private theorem proposition45_whole_half_bound {s j b : ℕ}
    (hlen : 2 * s + j + b = n) :
    (∀ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralFineRestoredHalfBound μ hμ hlen hform X (h23 n) δ hX hδ hwt ℓ) ∧
    (∀ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralFineRestoredHalfBound μᵈ hμᵈ hlen hform Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ ℓ) := by
  have hbound (hf : signedContent μ ≠ 0) := proposition45_half_bound μ hμ X δ hX hδ hwt h23
    hf (hu hf) H hH hpos Λ hΛ hΛreal hℓ hwidth hgap
  constructor
  · intro hform hp
    let hf := central_signedContent_ne_zero s hp μ hlen hform
    exact ⟨(Z_f hf).parameter, (Z_f hf).character, hbound hf⟩
  · intro hform
    refine dual_half_bound_of_selected_character μ hμ hlen hform X (h23 n) δ hX hδ hwt ℓ ?_
    intro hf
    exact ⟨(Z_f hf).parameter, (Z_f hf).character, hbound hf⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
open scoped CategoryTheory.MonObj in
/-- Compare the real invariant form carrying the residual signs with the given form. -/
private theorem proposition45_whole_signs
    {m : ℕ}
    (X : HC.{0} (splitSymplecticPresentation (Nat.succ m)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m)))
    (hX : (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).IsIrreducible)
    (hδ : (originalNativeCompactWeightData (Nat.succ m)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction δ)
    (H : ABPTV.InvariantHermitianForm (splitSymplecticPresentation (Nat.succ m)) X) (hH : H.Nondegenerate)
    (τ : CompactType (compactSymplecticCoordinateAlgebra (Nat.succ m))) (hτ : CompactWeightData.IsNeighbor («P» := (originalSymplecticCartanPair (Nat.succ m))) (originalNativeCompactWeightData (Nat.succ m)) δ τ)
    (hSigns : let Y := (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X)
      MovingSignResidualSigns («r» := (Nat.succ m)) Y δ τ) :
    τ.Occurs (V := X.obj.V) (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction ∧
      IndefiniteOn (X := X.obj.V) H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X) := by
  obtain ⟨F, hF, ⟨u, hu⟩, ⟨v, hv⟩⟩ := hSigns
  let form : X.obj.V →ₗ⋆[ℂ] X.obj.V →ₗ[ℂ] ℂ := F.toForm
  have hv₀ : (v : X.obj.V) ≠ 0 := by
    intro hz
    have hzero : form (v : X.obj.V) (v : X.obj.V) = 0 :=
      (congrArg (fun x : X.obj.V ↦ form x x) hz).trans (by simp only [map_zero])
    have hnegative : (form (v : X.obj.V) (v : X.obj.V)).re < 0 := hv
    exact (lt_irrefl (0 : ℝ)) (by simpa only [hzero, Complex.zero_re] using hnegative)
  have hvτ : (v : X.obj.V) ∈ τ.isotypic (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction := v.property
  have hocc : τ.Occurs (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction :=
    rationalCompactType_occurs_of_isotypic_ne_zero («A» := ((compactSymplecticCoordinateAlgebra (Nat.succ m)) : Type)) (U := X.obj.V) (v := (v : X.obj.V))
      (ABPTV.inCoordinates (splitSymplecticPresentation (Nat.succ m)) X).coaction τ hvτ hv₀
  constructor
  · exact hocc
  ·
    have hFne : F.toForm ≠ 0 := by
      intro hz
      have hz' : form (u : X.obj.V) (u : X.obj.V) = 0 :=
        LinearMap.congr_fun (LinearMap.congr_fun hz u.val) u.val
      have hp : 0 < (form (u : X.obj.V) (u : X.obj.V)).re := hu
      exact (lt_irrefl (0 : ℝ)) (by simpa only [hz', Complex.zero_re] using hp)
    have hHne : H.toForm ≠ 0 := by
      intro hz
      letI : Nontrivial X.obj.V := hX.1
      obtain ⟨w, hw⟩ := exists_ne (0 : X.obj.V)
      exact hw (hH.1 w (fun y ↦ LinearMap.congr_fun (LinearMap.congr_fun hz w) y))
    let XG := Spec (CommRingCat.of (compactSymplecticCoordinateAlgebra (Nat.succ m)))
    let K := points ℝ XG ℝ
    letI : TopologicalSpace K := realPointsTopology XG
    letI : T2Space K := realPoints_t2Space XG
    letI : IsTopologicalGroup K := realPoints_isTopologicalGroup (G := XG)
    letI : CompactSpace K := compactSpace_originalCompactRealPoints (Nat.succ m)
    letI : MeasurableSpace K := borel K
    letI : BorelSpace K := ⟨rfl⟩
    let ε := CompactRealPoints.pointHom (compactSymplecticCoordinateAlgebra (Nat.succ m))
    let φ := (Spec.mapMulEquiv (R := ℝ) (S := (compactSymplecticCoordinateAlgebra (Nat.succ m))) (T := ℝ)).symm
    have hsep : SeparatingPointFamily (fun k ↦ (ε k).ofConv) :=
      fun a b h ↦ compactOriginalRealPoints_separating (Nat.succ m) a b (fun k ↦ by
        have hk := h (φ.symm (WithConv.toConv k))
        change complexPoint (compactSymplecticCoordinateAlgebra (Nat.succ m)) (φ (φ.symm (WithConv.toConv k))).ofConv a =
          complexPoint (compactSymplecticCoordinateAlgebra (Nat.succ m)) (φ (φ.symm (WithConv.toConv k))).ofConv b at hk
        simpa only [MulEquiv.apply_symm_apply] using hk)
    have hreal (k : K) : (originalSymplecticPairConjugation (Nat.succ m)).coordinate.point (ε k) = ε k :=
      complexificationConjugation_fixed_realPoint (φ k).ofConv
    let H' := H.toPairForm X (originalSymplecticCartanPair_real (Nat.succ m))
      (compactOriginalRealPoints_separating (Nat.succ m))
    obtain ⟨a, ha, hscale⟩ := Representations.InvariantHermitianForm.pair_exists_nonzero_real_scalar
      ε hsep hreal F H' (CompactRealPoints.continuous_evaluation (compactSymplecticCoordinateAlgebra (Nat.succ m)))
      hX (ABPTV.admissible (splitSymplecticPresentation (Nat.succ m)) X) hFne hHne
    have humem : (u : X.obj.V) ∈ ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X :=
      ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation (Nat.succ m)) X (originalNativeCompactWeightData (Nat.succ m)) hδ (Or.inl rfl) u.property
    have hvmem : (v : X.obj.V) ∈ ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X :=
      ABPTV.isotypic_le_firstLevel (splitSymplecticPresentation (Nat.succ m)) X (originalNativeCompactWeightData (Nat.succ m)) hδ (Or.inr hτ) v.property
    have hdiag (w : X.obj.V) : (H.toForm w w).re = a * (form w w).re := by
      change (H'.toForm w w).re = _
      rw [hscale]
      simp only [form, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hindef := SectionThree.indefiniteOn_of_scaled_witnesses (J := X.obj.V) (V := X.obj.V)
      form H.toForm (LinearMap.id : X.obj.V →ₗ[ℂ] X.obj.V) (ABPTV.firstLevel (splitSymplecticPresentation (Nat.succ m)) (originalNativeCompactWeightData (Nat.succ m)) X)
      a ha (u : X.obj.V) (v : X.obj.V) humem hvmem hu hv (hdiag u) (hdiag v)
    exact hindef

/-- The two oriented conclusions for a central factor equal to the whole module. -/
def Proposition45WholeDetection (s j b : ℕ) :
    (reflected : Bool) →
      MovingSignInitialQuotient (if reflected then (Xᵈ).obj else (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X)) → Prop
  | false, start => ∃ τ : CompactType A,
    (D).IsHighestWeight τ (originalNativeCompactWeight n (fun i ↦ (signDetectingWeight s j b i : ℂ))) ∧
    Proposition45Detection μ H (centralWeight μ) (signDetectingWeight s j b) (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X) δ τ start
  | true, start => ∃ τ : CompactType A,
    (D).IsHighestWeight τ (originalNativeCompactWeight n (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))) ∧
    Proposition45Detection μ H (dualWeight (centralWeight μ)) (signDetectingWeight s j b)
      (Xᵈ).obj δᵈ (centralDualCompactType τ) start

/-- The chosen oriented ordinary datum when the central factor is the whole module. -/
def Proposition45ForWhole : Prop :=
  ∀ {s j b : ℕ}, 0 < j → ∀ (hlen : 2 * s + j + b = n) (reflected : Bool)
    (start : MovingSignInitialQuotient (if reflected then (Xᵈ).obj else (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X))),
    (match reflected, start with
      | false, start =>
        ∃ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
          CentralMovingSignInitialDatum μ hμ hlen hform X (h23 n) δ hX hδ hwt Λ h start
      | true, start =>
        ∃ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
          ∃ reflectedParameter, HasInfinitesimalCharacter (Xᵈ).obj.lieAction ((originalLowestPositiveCartan n μᵈ hμᵈ).centralCharacter reflectedParameter) ∧
            CentralMovingSignInitialDatum μᵈ hμᵈ hlen hform Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter h start) →
    Proposition45WholeDetection μ X δ H s j b reflected start

include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu in
private theorem proposition45_whole_detection
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (h44 : Lemma44Statement) (hc : c = 0) :
    Proposition45ForWhole μ hμ X δ hX hδ hwt h23 H Λ (h := h) := by
  intro s j b hj hlen reflected start hdata
  have hr := proposition45_whole_rank μ hc
  have hlen' : 2 * s + j + b = centralRank μ := hlen.trans hr.symm
  obtain ⟨_, hup, hlo⟩ := h44 (Nat.succ m) μ hμ
  have hhalf := proposition45_whole_half_bound μ hμ X δ hX hδ hwt h23
    H hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu hlen
  have hDetect {ξ τ₀ : Fin (centralRank μ) → ℤ} (hA : SignAmbientOccurrence μ ξ τ₀)
      (τ : CompactType A)
      (ht : (D).IsHighestWeight τ (originalNativeCompactWeight n (fun i ↦ (Classical.choose hA i : ℂ))))
      (hs : MovingSignResidualSigns (ABPTV.inCoordinates (splitSymplecticPresentation (m + 1)) X) δ τ) :
      SignAmbientTypeOccurs X μ hA ∧ IndefiniteOn H.toForm (ABPTV.firstLevel (splitSymplecticPresentation (m + 1)) D X) := by
    have hN := (Classical.choose_spec hA).2.2.2 δ τ hwt ht
    obtain ⟨hocc, hI⟩ := proposition45_whole_signs X δ hX hδ H hH τ hN hs
    exact ⟨⟨τ, ht, hocc⟩, hI⟩
  obtain ⟨σ, hσ⟩ := exists_signDetectingCompactType hj hlen
  unfold Proposition45WholeDetection
  cases reflected with
  | false =>
    obtain ⟨hform, hinit⟩ := hdata
    have hf (i : Fin (centralRank μ)) : centralWeight μ i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 :=
      (proposition45_whole_central μ hc i).trans (hform _)
    have hA := sign_ambient_occurrence μ hμ (centralWeight μ) hj hlen' hf (Or.inl rfl) hup hlo
    have hR := moving_sign_hc_ray
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ hlen hform X (h23 (Nat.succ m)) δ σ
      hX hδ hwt hσ hj Λ hΛ hΛreal hℓ hwidth hgap hinit (hhalf.1 hform)
    have hrow := proposition45_whole_ambient_direct μ hc
      (sign_normal_weight_ne_dual hj hlen' (centralWeight μ) hf) hA
    have hrow' : Classical.choose hA = signDetectingWeight s j b :=
      hrow.trans (funext fun i ↦ (signDetectingWeight_cast s j b hr i).symm)
    exact ⟨σ, hσ, hA, hR, hDetect hA σ (by rw [hrow']; exact hσ) hR.residualSigns⟩
  | true =>
    obtain ⟨hform, reflectedParameter, «hλ», hinit⟩ := hdata
    let τ := centralDualCompactType σ
    have ht := centralDualCompact_highest_integral (Nat.succ m) σ (signDetectingWeight s j b) hσ
    have hf (i : Fin (centralRank μ)) : dualWeight (centralWeight μ) i =
        if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
      simpa only [dualWeight, proposition45_whole_central μ hc, Fin.cast_rev, Fin.val_cast]
        using hform (Fin.cast hr i)
    have hA := sign_ambient_occurrence μ hμ (dualWeight (centralWeight μ)) hj hlen'
      hf (Or.inr rfl) hup hlo
    have hDualGap := centralDual_preserves_real_gap μ hμ X hX Λ hΛ hΛreal hgap
      reflectedParameter «hλ»
    have htDual : (D).IsHighestWeight (centralDualCompactType τ)
        (originalNativeCompactWeight (Nat.succ m) (fun a ↦ (signDetectingWeight s j b a : ℂ))) :=
      signDetectingType_highest_after_reflection τ ht
    have hR := moving_sign_hc_ray
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μᵈ hμᵈ hlen hform Xᵈ (h23 (Nat.succ m))
      δᵈ (centralDualCompactType τ) hXᵈ hδᵈ hwtᵈ htDual hj reflectedParameter «hλ»
      hDualGap.1 hℓ hwidth hDualGap.2 hinit (hhalf.2 hform)
    have hne : dualWeight (centralWeight μ) ≠ centralWeight μ := by
      intro heq
      apply sign_normal_weight_ne_dual hj hlen' (dualWeight (centralWeight μ)) hf
      exact heq.trans (by funext i; simp only [dualWeight, Fin.rev_rev, neg_neg])
    have hrow := proposition45_whole_ambient_reflected μ hc hne hA
    have hrow' : Classical.choose hA = dualWeight (signDetectingWeight s j b) :=
      hrow.trans (funext fun i ↦ congrArg Neg.neg
        ((congrArg (fun k : Fin (centralRank μ) ↦ signDetectingWeight s j b k)
          (Fin.cast_rev i hr.symm).symm).trans (signDetectingWeight_cast s j b hr i.rev).symm))
    exact ⟨τ, ht, hA, hR, hDetect hA τ (by rw [hrow']; exact ht)
      (centralDual_reflectedSigns hR.residualSigns)⟩

/-- The two oriented conclusions on the specified factor of a proper cut. -/
def Proposition45CutDetection
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (δ₀ : CompactType (compactSymplecticCoordinateAlgebra r)) (s j b : ℕ) :
    (reflected : Bool) →
      MovingSignInitialQuotient (if reflected then (centralDualObject r Y).obj else (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)) →
      Prop
  | false, start => ∃ τ : CompactType (compactSymplecticCoordinateAlgebra r),
    (Dᵣ).IsHighestWeight τ (ωᵣ (fun i ↦ (signDetectingWeight s j b i : ℂ))) ∧
    Proposition45Detection μ H (centralWeight μ) (signDetectingWeight s j b) (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) δ₀ τ start
  | true, start => ∃ τ : CompactType (compactSymplecticCoordinateAlgebra r),
    (Dᵣ).IsHighestWeight τ (ωᵣ (fun i ↦ (dualWeight (signDetectingWeight s j b) i : ℂ))) ∧
    Proposition45Detection μ H (dualWeight (centralWeight μ)) (signDetectingWeight s j b)
      (centralDualObject r Y).obj (centralDualCompactType δ₀) (centralDualCompactType τ) start

/-- All the exterior factors are fixed. The chosen datum is on the
actual central factor, in its direct or reflected orientation. -/
def Proposition45ForCentralCut (hc : c ≠ 0) : Prop :=
  ∀ (hf : signedContent μ ≠ 0)
    (S : CentralContentSelectedFactors μ hμ hc ((I_c hc).selectedLevi (h23 n)))
    (L : CentralCutLowestProduct μ hμ hc δ hX hδ hwt (h23 n) S),
    let Y := zeroGradeObject d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    let hY := zeroGradeObject_irreducible d₀ hd₀ S.W S.W_harishChandra S.W_irreducible
    let Y' := centralDualObject r Y
    let δ' := centralDualCompactType δ₀
    ∀ {s j b : ℕ}, 0 < j → ∀ (hlen : 2 * s + j + b = r) (reflected : Bool)
      (start : MovingSignInitialQuotient (if reflected then Y'.obj else Y.obj)),
      (match reflected, start with
        | false, start =>
          ∃ hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
            CentralMovingSignInitialDatum η hη hlen hform Y (h23 r) δ₀ hY
              L.lowestCentral L.highestCentral (zeroFactorFullParameter c (Ψ hf)) h start
        | true, start =>
          ∃ hform : ∀ i, dualWeight η i =
              if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
            ∃ reflectedParameter, HasInfinitesimalCharacter Y'.obj.lieAction
                ((originalLowestPositiveCartan r (dualWeight η) (dualWeight_antitone η hη)).centralCharacter reflectedParameter) ∧
              CentralMovingSignInitialDatum (dualWeight η) (dualWeight_antitone η hη) hlen hform Y' (h23 r) δ'
                (centralDualObject_irreducible r Y hY) (centralDualHC_lowest r Y δ₀ L.lowestCentral)
                (centralDualCompact_highest_integral r δ₀ η L.highestCentral) reflectedParameter h start) →
      Proposition45CutDetection μ X H Y δ₀ s j b reflected start

set_option maxHeartbeats 2400000 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap hu in
private theorem proposition45_for_central_cut
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (h44 : Lemma44Statement) (hc : c ≠ 0) :
    Proposition45ForCentralCut μ hμ X δ hX hδ hwt h23 H hc (h := h) := by
  intro hf S L Y δ₀ hY Y' δ' s j b hj hlen reflected start hdata
  let Zf := Z_f hf
  have hlow := proposition45_half_bound μ hμ X δ hX hδ hwt h23
    hf (hu hf) H hH hpos Λ hΛ hΛreal hℓ hwidth hgap
  obtain ⟨σ, hσ⟩ := exists_signDetectingCompactType hj hlen
  unfold Proposition45CutDetection
  cases reflected with
  | false =>
    obtain ⟨hform, hinit⟩ := hdata
    exact ⟨σ, hσ, proposition45_moving_sign_actual_central_cut
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ hf hc δ hX hδ hwt (h23 (Nat.succ m))
      S L h44 (h23 r) H hH Zf hj hlen hform σ hσ Λ hΛ hΛreal hℓ hwidth hgap hlow hinit⟩
  | true =>
    obtain ⟨hform, reflectedParameter, «hλ», hinit⟩ := hdata
    let τ := centralDualCompactType σ
    have hτ := centralDualCompact_highest_integral r σ (signDetectingWeight s j b) hσ
    exact ⟨τ, hτ, proposition45_moving_sign_actual_reflected_cut
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ hf hc δ hX hδ hwt (h23 (Nat.succ m))
      S L h44 (h23 r) H hH Zf hj hlen hform τ hτ Λ hΛ hΛreal
      hℓ hwidth hgap reflectedParameter «hλ» hinit hlow⟩

/-- The whole-module case chooses the oriented normal form and its
ordinary quotient. If the chosen sign set meets the moving lines, the
detecting type and its deformation exist. -/
def Proposition45WholeConclusion : Prop :=
  ∃ (s j b : ℕ) (hlen : 2 * s + j + b = n),
    ((∃ hform : ∀ i, μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralMovingSignChoice μ hμ hlen hform X h (Proposition45WholeDetection μ X δ H s j b false)) ∨
    (∃ hform : ∀ i, μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
      CentralMovingSignChoice μᵈ hμᵈ hlen hform Xᵈ h (Proposition45WholeDetection μ X δ H s j b true)))

/-- The proper-cut case chooses the two actual factors of the
selected Levi module and its product lowest type before choosing
the oriented ordinary quotient of its central factor. -/
def Proposition45CentralCutConclusion (hc : c ≠ 0) : Prop :=
  ∃ (S : CentralContentSelectedFactors μ hμ hc ((I_c hc).selectedLevi (h23 n)))
    (L : CentralCutLowestProduct μ hμ hc δ hX hδ hwt (h23 n) S),
    let Y := zeroGradeObject d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    ∃ (s j b : ℕ) (hlen : 2 * s + j + b = r),
      ((∃ hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
        CentralMovingSignChoice η hη hlen hform Y h (Proposition45CutDetection μ X H Y δ₀ s j b false)) ∨
      (∃ hform : ∀ i, dualWeight η i =
          if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1,
        CentralMovingSignChoice (dualWeight η) (dualWeight_antitone η hη) hlen hform
          (centralDualObject r Y) h (Proposition45CutDetection μ X H Y δ₀ s j b true)))

/-- A moving sign in either normalized ordinary datum supplies a sign
line and hence strictly positive sign count. -/
private theorem centralMovingSignInitialDatum_sign_count
    {rank s j b : ℕ} (weight : Fin rank → ℤ) (weightAntitone : Antitone weight) (hlen : 2 * s + j + b = rank)
    (hform : ∀ i, weight i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)
    (Y : HC.{0} (splitSymplecticPresentation rank).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair rank))
    (δ : CompactType (compactSymplecticCoordinateAlgebra rank)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation rank) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData rank).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation rank) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData rank).IsHighestWeight δ
      (originalNativeCompactWeight rank (fun i ↦ (weight i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan rank)) (h : ℝ)
    {start : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation rank) Y)}
    (hinit : CentralMovingSignInitialDatum weight weightAntitone hlen hform Y h23 δ hY hδ hwt ψ h start) :
    0 < j := by
  unfold CentralMovingSignInitialDatum at hinit
  by_cases hp : 0 < s
  · rw [dif_pos hp] at hinit
    obtain ⟨_, _, S, _, _, hcard, _, _, _, _, _, _, ⟨i, _, hi⟩, _⟩ := hinit
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨i, hi⟩
  · rw [dif_neg hp] at hinit
    obtain ⟨S, _, _, _, _, _, _, i, _, hi⟩ := hinit
    rw [← S.prop]
    exact Finset.card_pos.mpr ⟨i, hi⟩

omit h23 in
include hH hpos Λ hΛ hΛreal hℓ hwidth hgap in
/-- Proposition 4.5. The quotient and the relevant compact types are
constructed from the earlier results. The sign hypothesis is tested
at the nonnegative parameter of the chosen ordinary quotient. -/
theorem original_proposition45
    (hIntegrals : SplitFlagSeries.NormalizedStandardIntegralsStatement)
    (hSplitImage : PositiveSplitIntertwinerStatement)
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (hU : ∀ (content : Fin n → ℝ) (a : ℝ) (ha : 0 < a),
      (∃ i, |content i| = a) → ContentLevelUnitaryTheorems content a ha)
    (_hno : ¬ ABPTV.HasProperWeaklyGood («P» := originalSymplecticCartanPair (m + 1))
      (originalCompact_isLinearlyReductive (m + 1)) X)
    (_hocc : h ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) Λ) :
    (c = 0 → Proposition45WholeConclusion μ hμ X δ H (h := h)) ∧
    (∀ hc : c ≠ 0, Proposition45CentralCutConclusion μ hμ X δ hX hδ hwt
      symplecticTheorem23 H hc (h := h)) := by
  let h23 := symplecticTheorem23
  have h44 := original_lemma44 hSRV
  have hunitary (hf : signedContent μ ≠ 0) :
      @Proposition43UnitaryInputs (Nat.succ m) μ hμ X δ hX hδ hwt (h23 n) hf :=
    proposition43UnitaryInputs_of_classification n μ hμ X δ hX hδ hwt (h23 n) hf H hH hU Λ hΛ hΛreal
  obtain ⟨⟨s, j, b, ν, hν, _, hlen, hnormal, _⟩, _, _⟩ := h44 n μ hμ
  constructor
  · intro hc
    let hr := proposition45_whole_rank μ hc
    have hlen' := hlen.trans hr
    have hdetect : Proposition45ForWhole μ hμ X δ hX hδ hwt h23 H Λ (h := h) :=
      proposition45_whole_detection
        (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hwt h23 H hH hpos Λ hΛ hΛreal
        hℓ hwidth hgap hunitary h44 hc
    unfold Proposition45WholeConclusion
    refine ⟨s, j, b, hlen', ?_⟩
    rcases hν with hν | hν
    · have hform (i : Fin n) : μ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        simpa only [hν, proposition45_whole_central μ hc, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast]
          using hnormal (Fin.cast hr.symm i)
      refine Or.inl ⟨hform, centralMovingSignChoice_of_classification μ hμ hlen' hform hSRV
        X (h23 n) δ hX hδ hwt Λ hΛ hΛreal h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μ hμ hlen' hform X (h23 n) δ hX hδ hwt Λ h hinit
      exact hdetect hj hlen' false start ⟨hform, hinit⟩
    · have hform (i : Fin n) : μᵈ i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        have he : Fin.cast hr (Fin.cast hr.symm i).rev = i.rev := by
          simpa only [Fin.cast_cast, Fin.cast_eq_self] using Fin.cast_rev (Fin.cast hr.symm i) hr
        simpa only [hν, dualWeight, proposition45_whole_central μ hc, he, Fin.val_cast]
          using hnormal (Fin.cast hr.symm i)
      obtain ⟨reflectedParameter, «hλ», «hλreal», _⟩ :=
        centralDualHC_real_parameter μ hμ X Λ hΛ hΛreal
      refine Or.inr ⟨hform, centralMovingSignChoice_of_classification μᵈ hμᵈ hlen' hform hSRV
        Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter «hλ» «hλreal» h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count μᵈ hμᵈ hlen' hform
        Xᵈ (h23 n) δᵈ hXᵈ hδᵈ hwtᵈ reflectedParameter h hinit
      exact hdetect hj hlen' true start ⟨hform, reflectedParameter, «hλ», hinit⟩
  · intro hc
    let I := I_c hc
    let Z := I.selectedLevi (h23 n)
    obtain ⟨F, hF⟩ := (ABPTV.BottomLayerInput.selectedLevi_hermiticity I (h23 n)).mp ⟨H, hH⟩
    obtain ⟨S⟩ := centralContentSelectedFactors_exist μ hμ hc Z F hF
    obtain ⟨L⟩ := centralCutLowestProduct_exists μ hμ hc δ hX hδ hwt (h23 n) S
    let Y := zeroGradeObject d₀ hd₀ S.W S.W_harishChandra
    let δ₀ := zeroGradeCompactType d₀ hd₀ L.central
    let hY := zeroGradeObject_irreducible d₀ hd₀ S.W S.W_harishChandra S.W_irreducible
    have hf : signedContent μ ≠ 0 := by
      intro hz
      apply hc
      funext i
      norm_num [Function.comp_apply, congrFun hz i, centralContentValue]
    let Zf := ABPTV.BottomLayerInput.selectedLevi (I_f hf) (h23 n)
    let ψ := zeroFactorFullParameter c (Zf.parameter + (originalContentParabolic n μ hμ hf).rhoU)
    obtain ⟨hψ, hψreal⟩ := centralContentSelectedFactor_real_character μ hμ hf hc
      Z S δ hX hδ hwt Zf Λ hΛ hΛreal
    have hdetect := proposition45_for_central_cut
      (hIntegrals := hIntegrals) (hSplitImage := hSplitImage) μ hμ X δ hX hδ hwt h23 H hH hpos
      Λ hΛ hΛreal hℓ hwidth hgap hunitary h44 hc
    let hr := centralContentValue_zero_card μ
    have hlen' := hlen.trans hr.symm
    unfold Proposition45CentralCutConclusion
    refine ⟨S, L, s, j, b, hlen', ?_⟩
    rcases hν with hν | hν
    · have hform (i : Fin r) : η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        simpa only [hν, centralContentFactorWeight, Function.comp_apply, Fin.val_cast]
          using hnormal (Fin.cast hr i)
      refine Or.inl ⟨hform, centralMovingSignChoice_of_classification η hη hlen' hform hSRV
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ hψ hψreal h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count η hη hlen' hform
        Y (h23 r) δ₀ hY L.lowestCentral L.highestCentral ψ h hinit
      exact hdetect hf S L hj hlen' false start ⟨hform, hinit⟩
    · let η' := dualWeight η
      let hη' := dualWeight_antitone η hη
      have hform (i : Fin r) : η' i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1 := by
        have he : (Fin.cast hr i).rev = Fin.cast hr i.rev := (Fin.cast_rev i hr).symm
        simpa only [hν, dualWeight, η', centralContentFactorWeight, Function.comp_apply, he, Fin.val_cast]
          using hnormal (Fin.cast hr i)
      let Y' := centralDualObject r Y
      let δ' := centralDualCompactType δ₀
      let hY' := centralDualObject_irreducible r Y hY
      let hlow := centralDualHC_lowest r Y δ₀ L.lowestCentral
      let hwt' := centralDualCompact_highest_integral r δ₀ η L.highestCentral
      obtain ⟨reflectedParameter, «hλ», «hλreal», _⟩ :=
        centralDualHC_real_parameter η hη Y ψ hψ hψreal
      refine Or.inr ⟨hform, centralMovingSignChoice_of_classification η' hη' hlen' hform hSRV
        Y' (h23 r) δ' hY' hlow hwt' reflectedParameter «hλ» «hλreal» h _ ?_⟩
      intro start hinit
      have hj := centralMovingSignInitialDatum_sign_count η' hη' hlen' hform
        Y' (h23 r) δ' hY' hlow hwt' reflectedParameter h hinit
      exact hdetect hf S L hj hlen' true start ⟨hform, reflectedParameter, «hλ», hinit⟩

end Proposition45

end ClassicalFPP.SectionFour
