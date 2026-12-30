import AlgebraicFPP.Symplectic.SplitLevis
import AlgebraicFPP.HCForms
import ClassicalFPP.SectionFourCentralPrincipalSeries
import ClassicalFPP.SectionFourZeroPrincipalData

/-! The prescribed sign character for the actual all-zero-content case
of Lemma 4.4, obtained from the existing zero-factor constructions. -/

noncomputable section
open Langlands.HarishChandra

open Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped Classical TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable {r k : ℕ} (hk : k ≤ r)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  isKilling_complexification

/-- The character with exactly k sign coordinates occurs in the actual
finite Cartan restriction of the prescribed exterior lowest compact type.
This includes rank zero. -/
theorem centralFineCharacter_zeroPrincipal_occurs
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r
        (fun i ↦ (centralLineWeight r k i : ℂ)))) :
    (originalZeroFinePrincipalData r).FineOccurs
      (centralFineCharacter (zeroSignCartanPair r) hk) δ := by
  let T := zeroSignCartanPair r
  let N := originalZeroFinePrincipalData r
  let d := corestrictRationalComodule
    N.induction.parabolicData.compact.coordinate.toCoalgHom δ.action
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  cases r with
  | zero =>
    obtain ⟨g, v, hv, hd⟩ := groupAlgebra_exists_homogeneous d
    have hg : MonoidAlgebra.of ℂ (ZeroSignCharacters 0) g =
        (centralZeroSignCharacter hk : ZeroSignCoordinateAlgebra 0) := by
      apply congrArg (MonoidAlgebra.of ℂ (ZeroSignCharacters 0))
      exact Subsingleton.elim _ _
    have hvc : d.coact v = v ⊗ₜ[ℂ]
        (centralZeroSignCharacter hk : ZeroSignCoordinateAlgebra 0) := by
      rw [hd, hg]
    let f : ℂ →ₗ[ℂ] (Fin δ.dim → ℂ) := LinearMap.toSpanSingleton ℂ _ v
    refine ⟨f, ?_, ?_⟩
    · intro hf
      apply hv
      have h := LinearMap.congr_fun hf 1
      simpa only [f, LinearMap.toSpanSingleton_apply, one_smul,
        LinearMap.zero_apply] using h
    · apply LinearMap.ext
      intro z
      change ℂ at z
      change d.coact (z • v) =
        (f.rTensor (ZeroSignCoordinateAlgebra 0)) ((centralFineCharacter T hk).coact z)
      rw [map_smul, hvc, squareOneGKModule_coact, LinearMap.rTensor_tmul]
      rfl
  | succ n =>
    exact centralFineCharacter_occurs T N rfl hk δ hδ

/-- SR--V Proposition 4.1(c) applied to the same prescribed module with
the explicit character consisting of k sign lines and r-k trivial lines.
The conclusion is the authorized subquotient realization. -/
theorem centralZero_prescribed_sign_principal_parameter
    (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (hform : ∀ i, μ i = if i.val < k then 1 else 0)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ)))) :
    ∃ ν : Module.Dual ℂ (Fin r → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal
          (centralFineCharacter (zeroSignCartanPair r) hk) ν) ∧
      HasInfinitesimalCharacter Y.obj.lieAction
        ((originalLowestPositiveCartan r μ hμ).centralCharacter
          (OrdinaryInduction.ZeroFinePrincipalData.parameterWeight ν)) := by
  have he : μ = centralLineWeight r k := funext hform
  have hzero : IsCompactParameter μ 0 := by
    rw [he]
    exact centralLineWeight_compactParameter hk
  have hw := hδ
  rw [he] at hw
  exact h41 Y μ hμ δ hY hlow hδ hzero
    (centralFineCharacter (zeroSignCartanPair r) hk)
    (centralFineCharacter_fine (zeroSignCartanPair r) hk) (Module.finrank_self ℂ)
    (centralFineCharacter_zeroPrincipal_occurs hk δ hw)

/-- The prescribed k sign lines have genuine real split parameters
with exactly the absolute infinitesimal spectrum of the same module.
No replacement of the selected module by its numerical invariants occurs. -/
theorem centralZero_prescribed_sign_principal_real_spectrum
    (h41 : (originalZeroFinePrincipalData r).Proposition41cStatement)
    (Y : HC.{0} (splitSymplecticPresentation r).pair)
    (μ : Fin r → ℤ) (hμ : Antitone μ)
    (hform : ∀ i, μ i = if i.val < k then 1 else 0)
    (δ : CompactType (compactSymplecticCoordinateAlgebra r))
    (hY : (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).IsIrreducible)
    (hlow : (originalNativeCompactWeightData r).IsLowest (ABPTV.inCoordinates (splitSymplecticPresentation r) Y).coaction δ)
    (hδ : (originalNativeCompactWeightData r).IsHighestWeight δ
      (originalNativeCompactWeight r (fun i ↦ (μ i : ℂ))))
    (ψ : Module.Dual ℂ (originalNativeFullCartan r))
    (hψ : HasInfinitesimalCharacter Y.obj.lieAction
      ((originalLowestPositiveCartan r μ hμ).centralCharacter ψ))
    (hreal : ∀ i, ((originalNativeFullWeightBasis r).repr ψ i).im = 0) :
    ∃ ν : Module.Dual ℂ (Fin r → ℂ),
      Representations.IsSubquotient (ABPTV.inCoordinates (splitSymplecticPresentation r) Y)
        ((originalZeroFinePrincipalData r).principal
          (centralFineCharacter (zeroSignCartanPair r) hk) ν) ∧
      (∀ i, (OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).im = 0) ∧
      coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis r) ψ =
        Finset.univ.val.map
          (fun i ↦ |(OrdinaryInduction.ZeroFinePrincipalData.splitCoordinate ν i).re|) := by
  have he : μ = centralLineWeight r k := funext hform
  have hzero : IsCompactParameter μ 0 := by
    rw [he]
    exact centralLineWeight_compactParameter hk
  have hw := hδ
  rw [he] at hw
  exact (originalZeroFinePrincipalData r).exists_actual_split_parameter_absoluteSpectrum
    h41 Y μ hμ δ hY hlow hδ hzero (centralFineCharacter (zeroSignCartanPair r) hk)
    (centralFineCharacter_fine (zeroSignCartanPair r) hk) (Module.finrank_self ℂ)
    (centralFineCharacter_zeroPrincipal_occurs hk δ hw)
    ψ hψ hreal

end ClassicalFPP.SectionFour
