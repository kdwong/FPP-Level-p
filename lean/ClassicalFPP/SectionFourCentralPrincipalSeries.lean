import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourCentralFineCharacters
import ClassicalFPP.SectionFourCentralContents
import ClassicalFPP.ExternalOrdinaryInduction

/-! Principal-series existence for the prescribed zero-content compact type. -/

noncomputable section
open Langlands.HarishChandra
open LieAlgebra Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.OrdinaryInduction
open scoped TensorProduct Classical

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

def centralLineWeight (r k : ℕ) (i : Fin r) : ℤ := if i.val < k then 1 else 0

theorem centralLineWeight_antitone (r k : ℕ) : Antitone (centralLineWeight r k) := by
  intro i j hij
  simp only [centralLineWeight]
  split_ifs <;> omega

theorem centralLineWeight_compactParameter {r k : ℕ} (hk : k ≤ r) :
    IsCompactParameter (centralLineWeight r k) 0 := by
  apply (compactParameter_iff_signedContent _ (centralLineWeight_antitone r k) 0).mpr
  funext i
  have hlen : 2 * 0 + k + (r - k) = r := by omega
  have hform (i : Fin r) : centralLineWeight r k i =
      if i.val < 0 + k then 1 else if i.val < 0 + k + (r - k) then 0 else -1 := by
    have hi := i.isLt
    simp only [centralLineWeight, Nat.zero_add]
    split_ifs <;> omega
  simpa only [Nat.not_lt_zero, if_false, Nat.sub_zero, i.isLt, if_true, Pi.zero_apply] using
    (central_normal_signedContent _ hlen hform i).symm

theorem centralFineCharacter_fine {r k : ℕ} {t : Type} [LieRing t] [LieAlgebra ℂ t]
    (T : GKCoordinates (ZeroSignCoordinateAlgebra r) t) [T.Presentation] (hk : k ≤ r) :
    IsFineAt (centralFineCharacter T hk) 0 := by
  refine ⟨?_, squareOneGKModule_irreducible _ _ _, ?_⟩
  · change Module.Finite ℂ ℂ
    infer_instance
  · intro x v
    change (centralFineCharacter T hk).action x v = (0 : ℂ) • v
    rw [squareOneGKModule_action, zero_smul]

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

variable {n k : ℕ} {t : Type} [LieRing t] [LieAlgebra ℂ t]
    (T : GKCoordinates (ZeroSignCoordinateAlgebra (n + 1)) t) [T.Presentation]
    (N : ZeroFinePrincipalData (n + 1) T)
    (hcompact : N.induction.parabolicData.compact.coordinate = zeroSignRestriction (n + 1))
    (hk : k ≤ n + 1)

include hcompact in
theorem centralFineCharacter_occurs
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (centralLineWeight (n + 1) k i : ℂ)))) :
    N.FineOccurs (centralFineCharacter T hk) δ := by
  obtain ⟨v, hv, hco⟩ := original_compact_central_fine_character hk δ hδ
  let f : ℂ →ₗ[ℂ] (Fin δ.dim → ℂ) := LinearMap.toSpanSingleton ℂ _ v
  refine ⟨f, ?_, ?_⟩
  · intro hzero
    apply hv
    have h := LinearMap.congr_fun hzero 1
    simpa [f] using h
  · apply LinearMap.ext
    intro z
    change ℂ at z
    change TensorProduct.map LinearMap.id N.induction.parabolicData.compact.coordinate.toLinearMap
        (δ.action.coact (z • v)) =
      f.rTensor (ZeroSignCoordinateAlgebra (n + 1)) ((centralFineCharacter T hk).coact z)
    rw [hcompact, squareOneGKModule_coact, LinearMap.rTensor_tmul]
    simpa only [map_smul, hco, f, LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul']

include hcompact in
/-- SRV Proposition 4.1(c) supplies the split character for the same original
irreducible module. The fine-character occurrence and compact parameter zero
are conclusions of the preceding results, rather than additional hypotheses. -/
theorem central_fine_principal_series
    (h41 : N.Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).IsIrreducible) (hlow : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (centralLineWeight (n + 1) k i : ℂ)))) :
    ∃ ν : Module.Dual ℂ (Fin (n + 1) → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y) (N.principal (centralFineCharacter T hk) ν) ∧
        HasInfinitesimalCharacter Y.obj.lieAction
          ((originalLowestPositiveCartan (n + 1) (centralLineWeight (n + 1) k)
            (centralLineWeight_antitone (n + 1) k)).centralCharacter
              (ZeroFinePrincipalData.parameterWeight ν)) := by
  apply h41 Y (centralLineWeight (n + 1) k) (centralLineWeight_antitone (n + 1) k)
    δ hY hlow hδ (centralLineWeight_compactParameter hk) (centralFineCharacter T hk)
    (centralFineCharacter_fine T hk)
  · change Module.finrank ℂ ℂ = 1
    exact Module.finrank_self ℂ
  · exact centralFineCharacter_occurs T N hcompact hk δ hδ

include hcompact in
/-- For real infinitesimal character, the genuine split inducing coordinates
are real and have exactly the original absolute spectrum. The realized
subquotient remains the prescribed module, including at zero coordinates. -/
theorem central_fine_principal_series_real_spectrum
    (h41 : N.Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation (n + 1)).pair)
    (δ : CompactType (compactSymplecticCoordinateAlgebra (n + 1)))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).IsIrreducible) (hlow : (originalNativeCompactWeightData (n + 1)).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData (n + 1)).IsHighestWeight δ
      (originalNativeCompactWeight (n + 1) (fun i ↦ (centralLineWeight (n + 1) k i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan (n + 1)))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan (n + 1) (centralLineWeight (n + 1) k)
        (centralLineWeight_antitone (n + 1) k)).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis (n + 1)).repr ψ i).im = 0) :
    ∃ ν : Module.Dual ℂ (Fin (n + 1) → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation (n + 1)) Y) (N.principal (centralFineCharacter T hk) ν) ∧
      (∀ i, (ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis (n + 1)) ψ =
        Finset.univ.val.map (fun i ↦ |(ZeroFinePrincipalData.splitCoordinate ν i).re|) := by
  apply N.exists_actual_split_parameter_absoluteSpectrum h41 Y
    (centralLineWeight (n + 1) k) (centralLineWeight_antitone (n + 1) k) δ hY hlow hδ
    (centralLineWeight_compactParameter hk) (centralFineCharacter T hk)
    (centralFineCharacter_fine T hk) _ (centralFineCharacter_occurs T N hcompact hk δ hδ)
    ψ hψ hreal
  change Module.finrank ℂ ℂ = 1
  exact Module.finrank_self ℂ

end ClassicalFPP.SectionFour
