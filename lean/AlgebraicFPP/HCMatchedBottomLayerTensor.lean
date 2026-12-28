import ClassicalFPP.MatchedBottomLayerTensor
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedBottomLayerIsotypic

/-! The full inducing isotypic space and its bottom-layer coefficient tensor. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open ClassicalFPP.SectionFour (characterTwistLeviType)
open Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4000

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "γK" => P.compactLiePairConjugation hA C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint

variable (L : Representations.{u} Q.leviPair)
  (T : Representations.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

local notation "OT" => Q.compactOppositeTypeCoefficient hA hB T
local notation "W" => Q.CompactOppositeNilradicalCoinvariants hA hB (OT)
local notation "U" => Q.CompactOppositeDeterminantLeviSpace hA hB L
local notation "cW" => Q.compactOppositeNilradicalCoinvariantCoaction hA hB (OT)
local notation "cU" => Q.compactOppositeDeterminantLeviCoaction hA hB L

private local instance matchedQuotientAddGroup : AddCommGroup (W) :=
  Submodule.Quotient.addCommGroup _

private local instance matchedCoefficientAddGroup : AddCommGroup (U) :=
  TensorProduct.addCommGroup

local notation "M" => (letI := cW; letI := cU; TauCeti.Comodule.Hom ℂ B (W) (U))

private local instance matchedMultiplicityAddGroup : AddCommGroup (M) :=
  Module.addCommMonoidToAddCommGroup ℂ

local notation "ev" => (letI := cW; letI := cU;
  RationalComodule.evaluation («A» := B) («U» := (W)) (V := (U)))

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A matched coefficient tensor admits a linear lift with the original
Levi form as its exact pairing whenever its lift into the selected source
has the canonical quotient pairing. The quotient form can be fixed
before the compact type is varied. -/
theorem exists_calibrated_inducingLift_of_tensorLift_hc
    {X : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q L X)
    (hred : IsLinearlyReductive.{u} A)
    (H : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).InvariantHermitianForm (P.pairCoordinatesConjugation C.realAdjoint))
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (bL : L.InvariantHermitianForm γL)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (δ : CompactType A₀) (hT : T.IsIrreducible) (x : T.V) (hx : x ≠ 0)
    (hxH : ∀ s : D.h, T.action (s : P.k) x = (ξ + C.noncompactShift) s • x)
    (hxN : ∀ y : positiveRootSubalgebra D.h D.positiveElement, T.action (y : P.k) x = 0)
    (bT : T.InvariantHermitianForm γK) (hp : ∀ x : T.V, x ≠ 0 → 0 < (bT.toForm x x).re)
    (j : (M) ⊗[ℂ] (W) →ₗ[ℂ] F.source.V)
    (hbottom : ∀ z, linearMap F.inclusion (j z) ∈
      LinearMap.range (linearMap (Q.rightCohomologicalInductionBottomLayerMap hA L hB)))
    (hisotypic : ∀ z, linearMap F.inclusion (j z) ∈
      δ.isotypic (Q.rightCohomologicalInduction Q.degree L).coaction)
    (hpair : ∀ z t, H.toForm (linearMap F.quotient (j z)) (linearMap F.quotient (j t)) =
      ((Module.finrank ℂ (W) : ℂ) / (Module.finrank ℂ T.V : ℂ)) *
        Q.compactBottomLayerCoefficientSourceForm hA hB C.realAdjoint L φ bL ((ev) z) ((ev) t)) :
    ∃ f : τ.isotypic L.coaction →ₗ[ℂ] F.source.V,
      (∀ v, linearMap F.inclusion (f v) ∈
        LinearMap.range (linearMap (Q.rightCohomologicalInductionBottomLayerMap hA L hB))) ∧
      (∀ v, linearMap F.quotient (f v) ∈ δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction) ∧
      ∀ v w, H.toForm (linearMap F.quotient (f v)) (linearMap F.quotient (f w)) =
        bL.toForm (v : L.V) (w : L.V) := by
  obtain ⟨e, he⟩ := C.exists_bottomLayerTensorEquiv_inducingIsotypic L T φ τ ξ hτ hT x hx hxH hxN bT hp
  letI : Nontrivial T.V := hT.1
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hA hB T
    C.ambientConnected hT C.realAdjoint bT hp
  letI : Nontrivial (W) := hs.1
  letI : FiniteDimensional ℂ (W) := by
    change FiniteDimensional ℂ (T.V ⧸ _)
    infer_instance
  let t := Module.finrank ℂ T.V
  let d := Module.finrank ℂ (W)
  have ht : 0 < t := Module.finrank_pos
  have hd : 0 < d := Module.finrank_pos
  let r := Real.sqrt ((t : ℝ) / (d : ℝ))
  have hr : (r : ℂ) * (r : ℂ) * ((d : ℂ) / (t : ℂ)) = 1 := by
    have hr₀ : r * r * ((d : ℝ) / (t : ℝ)) = 1 := by
      rw [← pow_two, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      have hd₀ : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      have ht₀ : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
      field_simp [hd₀, ht₀]
    simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_one]
      using congrArg (fun x : ℝ ↦ (x : ℂ)) hr₀
  let f := (r : ℂ) • (j.comp e.toLinearMap)
  have hf (v : τ.isotypic L.coaction) : f v = (r : ℂ) • j (e v) := rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · intro v
    rw [hf, map_smul]
    exact Submodule.smul_mem _ _ (hbottom (e v))
  · intro v
    apply F.quotient_mem_isotypic_of_inclusion C hred δ
    rw [hf, map_smul]
    exact Submodule.smul_mem _ _ (hisotypic (e v))
  · intro v w
    let q := linearMap F.quotient
    let x := q (j (e v))
    let y := q (j (e w))
    have hv : q (f v) = (r : ℂ) • x := (congrArg q (hf v)).trans (q.map_smul _ _)
    have hw : q (f w) = (r : ℂ) • y := (congrArg q (hf w)).trans (q.map_smul _ _)
    have hxy : H.toForm x y = ((d : ℂ) / (t : ℂ)) * bL.toForm (v : L.V) (w : L.V) := by
      have hp := hpair (e v) (e w)
      change H.toForm x y = ((d : ℂ) / (t : ℂ)) *
        Q.compactBottomLayerCoefficientSourceForm hA hB C.realAdjoint L φ bL
          ((ev) (e v)) ((ev) (e w)) at hp
      let b := Q.compactBottomLayerCoefficientSourceForm hA hB C.realAdjoint L φ bL
      have heval : b ((ev) (e v)) ((ev) (e w)) =
          b (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ v : U)
            (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ w : U) :=
        congrArg₂ (fun x y : U ↦ b x y) (he v) (he w)
      have hcoeff :
          b (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ v : U)
            (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ w : U) =
          bL.toForm (v : L.V) (w : L.V) :=
        Q.compactBottomLayerInducingIsotypicEquiv_form hA hB L φ τ C.realAdjoint bL v w
      have hform := heval.trans hcoeff
      exact hp.trans (congrArg (fun c : ℂ ↦ ((d : ℂ) / (t : ℂ)) * c) hform)
    change H.toForm (q (f v)) (q (f w)) = _
    refine (congrArg₂ (fun x y : X.obj.V ↦ H.toForm x y) hv hw).trans ?_
    have hs : H.toForm ((r : ℂ) • x) ((r : ℂ) • y) =
        ((r : ℂ) * (r : ℂ)) * H.toForm x y := by
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply]
      ring
    rw [hs, hxy, ← mul_assoc, hr, one_mul]

end ClassicalFPP.BottomLayerCartan
