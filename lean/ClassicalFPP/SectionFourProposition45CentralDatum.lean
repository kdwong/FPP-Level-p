import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCBottomLayer
import ClassicalFPP.SectionFourProposition45OrdinaryRay
import ClassicalFPP.SectionFourProposition45RayForms
import ClassicalFPP.SectionFourCentralOrdinaryNormalizedFlag
import ClassicalFPP.SectionFourOrdinaryPlaneChamberCharacter
import ClassicalFPP.SectionFourCentralFineLeviPlaneBound
import ClassicalFPP.SectionFourCentralDualSpectrum
import ClassicalFPP.SectionFourCentralDualOrdinary

/-! The prescribed central quotient and its spectral cut. -/

noncomputable section
open Langlands.HarishChandra

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open Representation UniversalEnvelopingAlgebra
open MeasureTheory
open AlgebraicGeometry Langlands.AlgebraicGeometry
open scoped TensorProduct ComplexConjugate MonoidAlgebra InnerProductSpace

set_option quotPrecheck false

namespace ClassicalFPP.SectionFour

open scoped MovingSignInstances

local notation "v₀" => signDeformationOrigin

attribute [local instance 100] LieRing.ofAssociativeRing

section CentralDatum

set_option cleanup.letToHave false
set_option allowUnsafeReducibility true in
attribute [local reducible] originalNativeCompactWeightData
set_option allowUnsafeReducibility true in
attribute [local irreducible] OrdinaryInduction.NormalizedData.parameterFunctor
  OrdinaryInduction.NormalizedData.parameterEvaluation

variable {r s j b : ℕ} (η : Fin r → ℤ) (hη : Antitone η) (hlen : 2 * s + j + b = r)
  (hform : ∀ i, η i = if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

/-- The chosen inducing datum of Lemma 4.4 equipped with the cut in
its ordinary exponents. The quotient is the specified central module. -/
def CentralMovingSignDatum (Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates)
    (ℓ h : ℝ) (start : MovingSignInitialQuotient Y) : Prop :=
  if hp : 0 < s then
    let hs : 2 * s ≤ r := by omega
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    let O := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let T := ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
    let Pℓ := centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform
    let F := fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
    let C := centralLinearLeviCoordinates s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G O T) (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      S.card = j ∧ J.IsDominant ν ∧
      (∀ (X : G.splitSpace) (X₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        X.val.val = (1 : ℂ) ⊗ₜ[ℝ] X₀ → (ν X).im = 0) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane F Pℓ C) C.compact
        (centralOrdinarySubsetSign s hs S)) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y (J.data.ordinaryFrom Z ν),
      start = MovingSignInitialQuotient.ofPrescribed hq ∧
      (∀ i : centralOrdinaryLineIndices (n := r) s,
        let x := centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val
        0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x)) ∧
      (∀ i : Fin (r - s), i.val < s →
        let t := centralOrdinaryFactorExponent hs hp η hη hlen hform ν i
        0 ≤ t ∧ t ≤ ℓ) ∧
      (∃ i ∈ centralSignRayLines hs hp η hη hlen hform ν h, i ∈ S)
  else
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν),
      start = MovingSignInitialQuotient.ofPrescribed hq ∧
      (∀ i, let x := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re
        0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x)) ∧
      (∃ i ∈ zeroSignRayLines ν h, i ∈ S.val)

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
/-- Build the mixed moving datum from the prescribed central quotient.
The line gap follows from the infinitesimal character of that quotient.
The plane estimate is required at the very same inducing parameter. -/
theorem centralMovingSignDatum_of_prescribed_planes
    (hp : 0 < s) (hs : 2 * s ≤ r)
    (J : OrdinaryInduction.SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hp η hη hlen hform)
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
      (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
    (hJ : (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J)
    (Z : Representations.{0} J.leviPair) (S : Finset (centralOrdinaryLineIndices (n := r) s))
    (hS : S.card = j)
    (R : OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
      (OrdinaryInduction.LinearLeviCoordinates.plane
        (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
        (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
        (centralLinearLeviCoordinates s hs hp η hη hlen hform))
      (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
      (centralOrdinarySubsetSign s hs S))
    (ν : Module.Dual ℂ (centralOriginalCartanGeometry s hs hp η hη hlen hform).splitSpace)
    (hν : J.IsDominant ν)
    (hνreal : ∀ (X : (centralOriginalCartanGeometry s hs hp η hη hlen hform).splitSpace)
      (X₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
      X.val.val = (1 : ℂ) ⊗ₜ[ℝ] X₀ → (ν X).im = 0)
    {Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates}
    (hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y (J.data.ordinaryFrom Z ν))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.action
      ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ k, ((originalNativeFullWeightBasis r).repr Λ k).im = 0)
    {ℓ h : ℝ}
    (hgap : ∀ k, |((originalNativeFullWeightBasis r).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ k).re|)
    (hn : ∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k)
    (hplane : ∀ (k : Fin (r - s)), k.val < s →
      |(centralSignSplitCoordinate hs hp η hη hlen hform ν k).re / 2| + 1 / 2 ≤ ℓ)
    (hmove : ∃ i ∈ centralSignRayLines hs hp η hη hlen hform ν h, i ∈ S) :
    CentralMovingSignDatum η hη hlen hform Y ℓ h (MovingSignInitialQuotient.ofPrescribed hq) := by
  have hquotientMap := hq.2
  obtain ⟨q, hqs⟩ := hquotientMap
  let : Nontrivial Y.V := hq.1.1
  have hNonzeroVector := exists_ne (0 : Y.V)
  obtain ⟨v, hv⟩ := hNonzeroVector
  have hlines (i : centralOrdinaryLineIndices (n := r) s) :
      let x := centralOrdinaryFactorExponent hs hp η hη hlen hform ν i.val
      0 ≤ x ∧ (x ≤ ℓ ∨ h ≤ x) := by
    have h := centralOrdinaryPlaneQuotient_line_gap hs hp η hη hlen hform J
      (Z := Z) (γ := centralOrdinarySubsetSign s hs S) R ν (X := Y)
      q hqs v hv Λ hΛ hΛreal (ℓ := ℓ) (h₁ := h) hgap i
    rw [abs_of_nonneg (hn i.val)] at h
    exact ⟨hn i.val, h⟩
  have hplanes (k : Fin (r - s)) (hk : k.val < s) :
      let t := centralOrdinaryFactorExponent hs hp η hη hlen hform ν k
      0 ≤ t ∧ t ≤ ℓ := by
    have he := hn k
    have hb := hplane k hk
    refine ⟨he, ?_⟩
    simp only [centralOrdinaryFactorExponent, if_pos hk] at he ⊢
    rw [abs_of_nonneg he] at hb
    exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hb
  unfold CentralMovingSignDatum
  refine Eq.mpr (dif_pos hp) ?_
  exact ⟨J, Z, S, ν, hJ, hS, hν, hνreal, ⟨R⟩, hq, rfl, hlines, hplanes, hmove⟩

/-- In the line-only case the spectral equality for the prescribed
sign quotient supplies the entire cut in its ordinary exponents.
Use the spectrum of the very same inducing parameter, as in
centralZero_exists_prescribed_sign_quotient. -/
theorem centralMovingSignDatum_of_prescribed_lines
    (hs : s = 0)
    {Y : Representations.{0} (originalSymplecticCartanPair r).pairCoordinates}
    (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ))
    (hdom : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν)
    (hreal : ∀ k, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν k).im = 0)
    (hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient Y
      ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hspectrum : coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) Λ =
      Finset.univ.val.map (fun k ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν k).re))
    {ℓ h : ℝ}
    (hgap : ∀ k, |((originalNativeFullWeightBasis r).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ k).re|)
    (hmoving : ∃ k ∈ zeroSignRayLines ν h, k ∈ S.val) :
    CentralMovingSignDatum η hη hlen hform Y ℓ h (MovingSignInitialQuotient.ofPrescribed hq) := by
  let x (k : Fin r) := (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν k).re
  have hlines (k : Fin r) : 0 ≤ x k ∧ (x k ≤ ℓ ∨ h ≤ x k) := by
    have hk : x k ∈ coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) Λ := by
      rw [hspectrum]
      exact Multiset.mem_map.mpr ⟨k, by simp, rfl⟩
    unfold coordinateAbsoluteRealSpectrum at hk
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hk
    exact ⟨hdom.2 k, hi ▸ hgap i⟩
  unfold CentralMovingSignDatum
  rw [dif_neg (by simp [hs])]
  exact ⟨S, ν, hdom, hreal, hq, rfl, hlines, hmoving⟩

/-- The chosen realization at parameter zero. In the mixed case the
inner quotient records the character on the selected fine Levi of the
same module. All conditions involving the moving sign are imposed on
the sign set and parameter of this particular quotient. -/
def CentralMovingSignInitialDatum

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r)) (h : ℝ)
    (start : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)) : Prop :=
  if hp : 0 < s then
    let hs : 2 * s ≤ r := by omega
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    let O := ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
    let T := ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η
    let Pℓ := centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform
    let F := fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}
    let C := centralLinearLeviCoordinates s hs hp η hη hlen hform
    let B := originalContentBottomLayerInput r η hη
      (central_signedContent_ne_zero s hp η hlen hform) Y δ hY hδ hwt
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G O T) (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      S.card = j ∧ J.IsDominant ν ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane F Pℓ C) C.compact
        (centralOrdinarySubsetSign s hs S)) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν),
      start = MovingSignInitialQuotient.ofPrescribed hq ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      (∃ k ∈ centralSignRayLines hs hp η hη hlen hform ν h, k ∈ S) ∧
      ∃ γ : Representations.{0} J.cartanPair,
        OrdinaryInduction.IsFineAt γ (G.lambda - G.rhoU) ∧
        ∃ q : J.data.innerPrincipal γ ν ⟶ (B.selectedLevi h23).inducing,
          Function.Surjective (Representations.linearMap q)
  else
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν),
      start = MovingSignInitialQuotient.ofPrescribed hq ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) Λ =
        Finset.univ.val.map (fun i ↦ (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re) ∧
      ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val

/-- The absolute spectrum of a prescribed line quotient follows from
its split infinitesimal character at the same parameter. -/
theorem centralMovingSignInitialDatum_of_prescribed_line_character
    (hs : s = 0)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r)) (h : ℝ)
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0)
    (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ))
    (hdom : OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν)
    (hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
      ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν))
    (hν : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter
      (OrdinaryInduction.ZeroFinePrincipalData.parameterWeight ν)))
    (hmoving : ∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) :
    CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h
      (MovingSignInitialQuotient.ofPrescribed hq) := by
  let : Nontrivial Y.obj.V := hY.1
  obtain ⟨v, hv⟩ := exists_ne (0 : Y.obj.V)
  have he : (originalLowestPositiveCartan r η hη).centralCharacter
      (OrdinaryInduction.ZeroFinePrincipalData.parameterWeight ν) =
      (originalLowestPositiveCartan r η hη).centralCharacter Λ := by
    ext z
    exact smul_left_injective ℂ hv ((hν z v).symm.trans (hΛ z v))
  obtain ⟨hr, hspec⟩ := originalNative_centralCharacter_real_absoluteSpectrum
    r η hη (OrdinaryInduction.ZeroFinePrincipalData.parameterWeight ν) Λ he hΛreal
  unfold CentralMovingSignInitialDatum
  rw [dif_neg (by omega : ¬ 0 < s)]
  refine ⟨S, ν, hdom, ?_, hq, rfl, hspec.symm.trans ?_, hmoving⟩
  · simpa only [OrdinaryInduction.ZeroFinePrincipalData.parameterWeight_coordinates] using hr
  · unfold coordinateAbsoluteRealSpectrum
    congr 1
    funext i
    rw [OrdinaryInduction.ZeroFinePrincipalData.parameterWeight_coordinates, abs_of_nonneg (hdom.2 i)]

/-- Choose the actual line quotient before imposing the moving-sign
condition. The real spectral identity belongs to this very quotient. -/
theorem centralMovingSignInitialDatum_of_srv_lines
    (hs : s = 0)
    (hSRV : (originalZeroFinePrincipalData r).Proposition41LanglandsStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0) :
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν),
      ∀ h, (∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) →
        CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h
          (MovingSignInitialQuotient.ofPrescribed hq) := by
  have hline (i : Fin r) : η i = if i.val < j then 1 else 0 := by
    rw [hform]
    split_ifs <;> omega
  obtain ⟨S, ν, hdom, hreal, hspec, hq⟩ := centralZero_exists_prescribed_sign_quotient
    (by omega : j ≤ r) hSRV Y η hη hline δ hY hδ hwt Λ hΛ hΛreal
  refine ⟨S, ν, hdom, hreal, hq, fun h hmove ↦ ?_⟩
  unfold CentralMovingSignInitialDatum
  rw [dif_neg (by omega : ¬ 0 < s)]
  exact ⟨S, ν, hdom, hreal, hq, rfl, hspec, hmove⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
/-- In the plane case the choice from SR--V retains the inner quotient
on the same split parameter as the outer quotient of the prescribed
module. The moving condition is tested after this choice. -/
theorem centralMovingSignInitialDatum_of_srv_planes
    (hp : 0 < s) (hs : 2 * s ≤ r)
    (hSRV : (centralOriginalInductionGeometry s hs hp η hη hlen hform).RealLanglandsRealizationStatement)
    (hclass : ∀ J : OrdinaryInduction.SRV.InductionGeometry
      (centralOriginalCartanGeometry s hs hp η hη hlen hform)
      (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
      (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η),
      OrdinaryInduction.SRV.InductionGeometry.LinearDiscreteSeriesClassificationStatement
        (O₀ := centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q}) J)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0) :
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
      (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      J.IsDominant ν ∧ S.card = j ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν),
      ∀ h,
        (∃ k ∈ centralSignRayLines hs hp η hη hlen hform ν h, k ∈ S) →
        CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h
          (MovingSignInitialQuotient.ofPrescribed hq) := by
  have hInductionData :=
    centralPlaneInducingDatum_and_fineLevi_of_srv s hs hp η hη hlen hform h23 hSRV hclass
      Y δ hY hδ hwt Λ hΛ hΛreal
  obtain ⟨J, hJ, Z, S, ν, hcard, hdom, hreal, hplanes, hq, hzero, γ, hγ, _, f, hf⟩ := hInductionData
  have hGrading := centralOrdinaryGrading_exists_realSplit hs hp η hη hlen hform J
  obtain ⟨x, hx⟩ := hGrading
  obtain ⟨R⟩ := hplanes
  obtain ⟨hY', q, hq'⟩ := hq
  let F := centralOrdinaryQuarterTurns_flagConjugacy hs hp η hη hlen hform J x hx hJ
  let ν' := F.parameter ν
  have ht := centralOrdinaryQuarterTurns_prescribed hs hp η hη hlen hform
    J x hx hJ Z S R γ ν hγ hzero
  change QuarterTurnQuotients F Z γ ν at ht
  unfold QuarterTurnQuotients at ht
  have hQR := ht q f hq' hf
  obtain ⟨_, _, q', f', _, _, hsurj', hf'⟩ := hQR
  have hdom' : F.geometry.IsDominant ν' :=
    centralOrdinaryQuarterTurns_dominant hs hp η hη hlen hform J x hx hJ ν hdom
  have hreal' := centralOrdinaryQuarterTurns_parameter_real hs hp η hη hlen hform J x hx hJ ν hreal
  have hexp (i : Fin (r - s)) :
      centralOrdinaryFactorExponent hs hp η hη hlen hform ν' i =
        |centralOrdinaryFactorExponent hs hp η hη hlen hform ν i| := by
    refine Eq.trans ?_ (centralOrdinaryPositiveParameter_exponent hs hp η hη hlen hform J ν hdom x hx i)
    exact congrArg (fun z : ℂ ↦ z.re / (if i.val < s then 2 else 1 : ℝ))
      (centralOrdinaryQuarterTurns_parameter_coordinate hs hp η hη hlen hform J x hx hJ ν i)
  have hnonneg (i : Fin (r - s)) := (hexp i).trans_ge (abs_nonneg _)
  have hJ' : (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions
      F.geometry := by
    have he := F.geometry_sameCompactRestrictions
    unfold OrdinaryInduction.SRV.InductionGeometry.SameCompactRestrictions at hJ he ⊢
    exact ⟨he.1.trans hJ.1, he.2.1.trans hJ.2.1, he.2.2.1.trans hJ.2.2.1,
      he.2.2.2.1.trans hJ.2.2.2.1, he.2.2.2.2.trans hJ.2.2.2.2⟩
  have hpres : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
      (F.geometry.data.ordinaryFrom Z ν') := ⟨hY', q', hsurj'⟩
  refine ⟨F.geometry, Z, S, ν', hJ', hdom', hcard, hreal', hnonneg, ⟨R⟩, hpres, fun h hmove ↦ ?_⟩
  unfold CentralMovingSignInitialDatum
  rw [dif_pos hp]
  exact ⟨F.geometry, Z, S, ν', hJ', hcard, hdom', hreal', ⟨R⟩, hpres, rfl, hnonneg, hmove, γ, hγ, f', hf'⟩

/-- A prescribed quotient with its sign lines specified before testing
whether a sign line moves. The split parameter is the nonnegative
parameter used to start the deformation. -/
def CentralMovingSignChoice

    (Y : HC.{0} (splitSymplecticPresentation r).pair) (h : ℝ)
    (conclusion : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) → Prop) : Prop :=
  if hp : 0 < s then
    let hs : 2 * s ≤ r := by omega
    let G := centralOriginalCartanGeometry s hs hp η hη hlen hform
    ∃ (J : OrdinaryInduction.SRV.InductionGeometry G
        (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs)
        (ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs η))
      (Z : Representations.{0} J.leviPair)
      (S : Finset (centralOrdinaryLineIndices (n := r) s)) (ν : Module.Dual ℂ G.splitSpace),
      (centralOriginalInductionGeometry s hs hp η hη hlen hform).SameCompactRestrictions J ∧
      J.IsDominant ν ∧ S.card = j ∧
      (∀ (x : G.splitSpace) (x₀ : LieAlgebra.Symplectic.sp (Fin r) ℝ),
        x.val.val = (1 : ℂ) ⊗ₜ[ℝ] x₀ → (ν x).im = 0) ∧
      (∀ k, 0 ≤ centralOrdinaryFactorExponent hs hp η hη hlen hform ν k) ∧
      Nonempty (OrdinaryInduction.DiscretePlaneTensorRealization Z (fun _ ↦ 2)
        (OrdinaryInduction.LinearLeviCoordinates.plane
          (fun q : Fin (r - s) ↦ {i : Fin r // centralSplitAxis s hs i = q})
          (centralOriginalOrdinaryLeviPair s hs hp η hη hlen hform)
          (centralLinearLeviCoordinates s hs hp η hη hlen hform))
        (centralLinearLeviCoordinates s hs hp η hη hlen hform).compact
        (centralOrdinarySubsetSign s hs S)) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) (J.data.ordinaryFrom Z ν),
        (∃ k ∈ centralSignRayLines hs hp η hη hlen hform ν h, k ∈ S) →
          conclusion (MovingSignInitialQuotient.ofPrescribed hq)
  else
    ∃ (S : Set.powersetCard (Fin r) j) (ν : Module.Dual ℂ (Fin r → ℂ)),
      OrdinaryInduction.ZeroFinePrincipalData.IsDominant ν ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      ∃ hq : OrdinaryInduction.ComparisonData.IsPrescribedQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal (centralSubsetSignModule S.val) ν),
        (∃ i ∈ zeroSignRayLines ν h, i ∈ S.val) → conclusion (MovingSignInitialQuotient.ofPrescribed hq)

/-- The classification used in Lemma 4.4 gives the initial datum for
the very quotient on which the moving-sign condition is imposed. -/
theorem centralMovingSignChoice_of_classification
    (hSRV : OrdinaryInduction.SRV.SymplecticClassificationStatements)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ i, ((originalNativeFullWeightBasis r).repr Λ i).im = 0)
    (h : ℝ) (conclusion : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) → Prop)
    (detect : ∀ start, CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start →
      conclusion start) :
    CentralMovingSignChoice η hη hlen hform Y h conclusion := by
  unfold CentralMovingSignChoice
  by_cases hp : 0 < s
  · rw [dif_pos hp]
    have hs : 2 * s ≤ r := by omega
    have hPlaneChoice :=
      centralMovingSignInitialDatum_of_srv_planes η hη hlen hform hp hs
        (hSRV.real r s j b hs hp η hη hlen hform) (hSRV.discrete r s j b hs hp η hη hlen hform)
        Y h23 δ hY hδ hwt Λ hΛ hΛreal
    obtain ⟨J, Z, S, ν, hJ, hdom, hcard, hreal, hnonneg, hplanes, hq, hm⟩ := hPlaneChoice
    exact ⟨J, Z, S, ν, hJ, hdom, hcard, hreal, hnonneg, hplanes, hq, fun hmove ↦ detect _ (hm h hmove)⟩
  · rw [dif_neg hp]
    have hLineChoice :=
      centralMovingSignInitialDatum_of_srv_lines η hη hlen hform (by omega) (hSRV.zero r)
        Y h23 δ hY hδ hwt Λ hΛ hΛreal
    obtain ⟨S, ν, hdom, hreal, hq, hm⟩ := hLineChoice
    exact ⟨S, ν, hdom, hreal, hq, fun hmove ↦ detect _ (hm h hmove)⟩

/-- The half-content bound on the restored character of the selected
fine Levi of the specified central module. -/
def CentralFineRestoredHalfBound

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ)))) (ℓ : ℝ) : Prop :=
  ∀ hp : 0 < s,
    let h₀ := central_signedContent_ne_zero s hp η hlen hform
    let Q := originalContentParabolic r η hη h₀
    let B := originalContentBottomLayerInput r η hη h₀ Y δ hY hδ hwt
    ∃ reflectedParameter : Module.Dual ℂ (originalNativeFullCartan r),
      Q.HasLeviInfinitesimalCharacter (B.selectedLevi h23).inducing reflectedParameter ∧
      ∀ i, |signedContent η i| = 1 / 2 →
        |((originalNativeFullWeightBasis r).repr (reflectedParameter + (show Module.Dual ℂ (originalNativeFullCartan r) from Q.rhoU)) i).re| ≤ ℓ

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 650000 in
/-- The bounded datum follows from the spectral gap and the half-content
bound on the restored fine character. Both quotient maps remain at the
same parameter throughout the proof. -/
theorem centralMovingSignDatum_of_spectral_cut

    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (h23 : ABPTV.Theorem23Statement (originalSymplecticCartanPair r))
    (δ : CompactType (compactSymplecticCoordinateAlgebra r)) (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hδ : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hwt : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (η i : ℂ))))
    (Λ : Module.Dual ℂ (originalNativeFullCartan r))
    (hΛ : HasInfinitesimalCharacter Y.obj.lieAction ((originalLowestPositiveCartan r η hη).centralCharacter Λ))
    (hΛreal : ∀ k, ((originalNativeFullWeightBasis r).repr Λ k).im = 0)
    {ℓ h : ℝ}
    (hgap : ∀ k, |((originalNativeFullWeightBasis r).repr Λ k).re| ≤ ℓ ∨
      h ≤ |((originalNativeFullWeightBasis r).repr Λ k).re|)
    {start : MovingSignInitialQuotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)}
    (hinit : CentralMovingSignInitialDatum η hη hlen hform Y h23 δ hY hδ hwt Λ h start)
    (hhalf : CentralFineRestoredHalfBound η hη hlen hform Y h23 δ hY hδ hwt ℓ) :
    CentralMovingSignDatum η hη hlen hform (ABPTV.inCoordinates (splitSymplecticPresentation r) Y) ℓ h start := by
  unfold CentralMovingSignInitialDatum at hinit
  by_cases hp : 0 < s
  · have hs : 2 * s ≤ r := by omega
    rw [dif_pos hp] at hinit
    obtain ⟨J, Z, S, ν, hJ, hS, hν, hreal, ⟨R⟩, hq, rfl, hn, hmove, γ, hγ, q, hsurj⟩ := hinit
    have hBoundChoice := hhalf hp
    obtain ⟨reflectedParameter, «hλ», hlow⟩ := hBoundChoice
    let h₀ := central_signedContent_ne_zero s hp η hlen hform
    let B := originalContentBottomLayerInput r η hη h₀ Y δ hY hδ hwt
    let M := (B.selectedLevi h23).inducing
    let : Nontrivial M.V := (B.selectedLevi h23).irreducible.1
    have hNonzeroInducing := exists_ne (0 : M.V)
    obtain ⟨x, hx⟩ := hNonzeroInducing
    have hplane := centralFineLevi_plane_bound_of_half_content hs
      hp η hη hlen hform J γ hγ ν M x hx q hsurj reflectedParameter «hλ» ℓ
      (fun i hi ↦ hlow i hi)
    have hdatum := centralMovingSignDatum_of_prescribed_planes η hη hlen hform hp hs
      J hJ Z S hS R ν hν hreal (Y := (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)) hq Λ hΛ hΛreal
      (ℓ := ℓ) (h := h) hgap hn hplane hmove
    exact hdatum
  · rw [dif_neg hp] at hinit
    obtain ⟨S, ν, hν, hreal, hq, rfl, hspectrum, hmove⟩ := hinit
    exact centralMovingSignDatum_of_prescribed_lines η hη hlen hform (by omega : s = 0)
      S ν hν hreal hq Λ hspectrum hgap hmove

end CentralDatum

end ClassicalFPP.SectionFour
