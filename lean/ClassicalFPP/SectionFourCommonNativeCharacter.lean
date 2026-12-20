import ClassicalFPP.PositiveCartanConjugateCharacter
import ClassicalFPP.RootGradingTransportComplex
import ClassicalFPP.SectionFourCentralCommonRootWords
import ClassicalFPP.SectionFourCentralCartanChangeCentre
import ClassicalFPP.SectionFourOriginalAmbientParameterSpectrum

/-! Transport from the common mixed Cartan to the original native
Cartan, with the original ordered weight coordinates. -/

noncomputable section

open Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem character_of_cartan_transport {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (A B : LieSubalgebra ℂ L) [A.IsCartanSubalgebra] [B.IsCartanSubalgebra]
    (Φ : L ≃ₗ⁅ℂ⁆ L) (hΦ : A.map Φ.toLieHom = B)
    (F : A.root ≃ B.root)
    (hF : ∀ (α : A.root) (X : A), (F α).1 (Φ.ofSubalgebras A B hΦ X) = α.1 X)
    (H : B) (hH : ∀ β : B.root, (β.1 H).re ≠ 0) (lam : Module.Dual ℂ B) :
    let f := Φ.ofSubalgebras A B hΦ
    ∃ hH' : ∀ α : A.root, (α.1 (f.symm H)).re ≠ 0,
      ((PositiveCartan.mk B H hH).centralCharacter lam).comp (envelopingCenterMapOfLieEquiv Φ) =
        (PositiveCartan.mk A (f.symm H) hH').centralCharacter (lam.comp f.toLinearMap) := by
  intro f
  have he : f (f.symm H) = H := f.apply_symm_apply H
  have hH' (α : A.root) : (α.1 (f.symm H)).re ≠ 0 := by
    have h : (F α).1 (f (f.symm H)) = α.1 (f.symm H) := hF α _
    rw [he] at h
    rw [← h]
    exact hH (F α)
  let C := PositiveCartan.mk A (f.symm H) hH'
  let C' := PositiveCartan.mk B H hH
  have hm : positiveRootSubalgebra A (f.symm H) =
      (positiveRootSubalgebra B (f (f.symm H))).comap Φ.toLieHom :=
    positiveRootSubalgebra_comap_of_complex_lieEquiv Φ A B hΦ (f.symm H)
  rw [he] at hm
  have hn (X : positiveRootSubalgebra A (f.symm H)) :
      Φ X.val ∈ positiveRootSubalgebra B H :=
    (congrArg (fun S : LieSubalgebra ℂ L ↦ X.val ∈ S) hm).mp X.property
  refine ⟨hH', PositiveCartan.centralCharacter_comp_centerMap_of_shiftedWeight
    C C' Φ f (fun X ↦ rfl) hn (lam.comp f.toLinearMap) lam ?_⟩
  intro X
  exact congrArg (fun t : ℂ ↦ lam (f X) + t) (PositiveCartan.rho_eval_transport C C' F f he hF X)

variable {n s : ℕ} (hs : 2 * s ≤ n)

private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  isKilling_complexification

local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ
local notation "a" => originalNativeFullCartan n
local notation "b" => centralCommonCartan s hs
local notation "E" => centralNativeFullCartanAmbientEquiv s hs
local notation "e" => centralNativeFullCartanEquiv s hs
local notation "z" => centralCommonCartanCoordinates s hs

/-- The transported parameter has exactly the coefficients obtained
by evaluation on the corresponding unit coordinates of the mixed Cartan. -/
theorem commonNativeParameter_weightCoordinate (lam : Module.Dual ℂ b) (i : Fin n) :
    (originalNativeFullWeightBasis n).repr (lam.comp (e).toLinearMap) i =
      lam ((z).symm (Pi.single i 1)) := by
  let H := (z).symm (Pi.single i 1)
  let X := (e).symm H
  let ψ := lam.comp (e).toLinearMap
  have hX : originalNativeFullCartanCoordinates n X = Pi.single i 1 :=
    (z).apply_symm_apply _
  have hsum := congrArg (fun weight : Module.Dual ℂ (a) ↦ weight X)
    ((originalNativeFullWeightBasis n).sum_repr ψ)
  have he : (∑ j, (originalNativeFullWeightBasis n).repr ψ j *
      originalNativeFullCartanCoordinates n X j) = ψ X := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      originalNativeFullWeightBasis_eval] using hsum
  rw [hX] at he
  have hcoord : (originalNativeFullWeightBasis n).repr ψ i = ψ X := by
    simpa [Pi.single_apply] using he
  exact hcoord.trans (congrArg lam ((e).apply_symm_apply H))

/-- The multiset of absolute real coordinates is retained by this
comparison of the two ordered Cartans. -/
theorem commonNativeParameter_absoluteSpectrum (lam : Module.Dual ℂ b) :
    coordinateAbsoluteRealSpectrum (originalNativeFullWeightBasis n) (lam.comp (e).toLinearMap) =
      Finset.univ.val.map (fun i : Fin n ↦ |(lam ((z).symm (Pi.single i 1))).re|) := by
  simp only [coordinateAbsoluteRealSpectrum, commonNativeParameter_weightCoordinate hs]

/-- The native chamber transported from the mixed chamber has the
pulled-back infinitesimal parameter. The ambient map on centres is
retained in the equality of characters. -/
theorem commonNativeParameter_character (H : b)
    (hH : ∀ β : (b).root, (β.1 H).re ≠ 0) (lam : Module.Dual ℂ b) :
    ∃ hH' : ∀ α : (a).root, (α.1 ((e).symm H)).re ≠ 0,
      ((PositiveCartan.mk b H hH).centralCharacter lam).comp
        (envelopingCenterMapOfLieEquiv (E)) =
      (PositiveCartan.mk a ((e).symm H) hH').centralCharacter (lam.comp (e).toLinearMap) := by
  obtain ⟨F, hF, _⟩ := centralCommon_exists_rootEquiv s hs
  exact character_of_cartan_transport a b (E) (centralNativeFullCartan_map s hs) F hF H hH lam

/-- The pullback to the native Cartan represents the character of the
same module. The mixed-to-native passage fixes the enveloping centre. -/
theorem commonNativeParameter_hasInfinitesimalCharacter
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (H : b) (hH : ∀ β : (b).root, (β.1 H).re ≠ 0) (lam : Module.Dual ℂ b)
    (hd : HasInfinitesimalCharacter d ((PositiveCartan.mk b H hH).centralCharacter lam)) :
    ∃ hH' : ∀ α : (a).root, (α.1 ((e).symm H)).re ≠ 0,
      HasInfinitesimalCharacter d
        ((PositiveCartan.mk a ((e).symm H) hH').centralCharacter (lam.comp (e).toLinearMap)) := by
  obtain ⟨hH', hχ⟩ := commonNativeParameter_character hs H hH lam
  have hc (u : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
      envelopingCenterMapOfLieEquiv (E) u = u := by
    apply Subtype.ext
    change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ (E)).toAlgHom u.val = u.val
    rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
    exact centralNativeFullCartanAmbientEquiv_fixes_centre s hs u
  refine ⟨hH', fun u v ↦ ?_⟩
  have hparam := DFunLike.congr_fun hχ u
  rw [AlgHom.comp_apply, hc u] at hparam
  exact (hd u v).trans (congrArg (fun c : ℂ ↦ c • v) hparam)

end ClassicalFPP.SectionFour
