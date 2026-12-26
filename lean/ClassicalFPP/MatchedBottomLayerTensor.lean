import ClassicalFPP.BottomLayerInducingHighestWeight
import ClassicalFPP.CompactBottomLayerTensorNondegenerate
import ClassicalFPP.CompactQuotientLeviType
import ClassicalFPP.CompactReferenceForms
import ClassicalFPP.DeterminantShiftCompactType
import ClassicalFPP.SelectedBottomLayerIsotypic
import ClassicalFPP.FullCompactTensorRange

/-! The full inducing isotypic space and its bottom-layer coefficient tensor. -/

noncomputable section

set_option quotPrecheck false
set_option Elab.async false

open CategoryTheory ClassicalFPP.GKModule ClassicalFPP.RationalComodule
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
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B}
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "γK" => P.compactLiePairConjugation hA C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint

variable (L : GKModule.{u} Q.leviPair)
  (T : GKModule.{u} (P.compactLiePair C.ambientPoints)) [FiniteDimensional ℂ T.V]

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

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The entire original Levi isotypic space identifies with the
coefficient tensor for a matched compact highest weight. The
identification preserves the determinant-normalized evaluation. -/
theorem exists_bottomLayerTensorEquiv_inducingIsotypic
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hT : T.IsIrreducible) (x : T.V) (hx : x ≠ 0)
    (hxH : ∀ s : D.h, T.action (s : P.k) x = (ξ + C.noncompactShift) s • x)
    (hxN : ∀ y : positiveRootSubalgebra D.h D.positiveElement, T.action (y : P.k) x = 0)
    (bT : T.InvariantHermitianForm γK) (hp : ∀ x : T.V, x ≠ 0 → 0 < (bT.toForm x x).re) :
    ∃ f : τ.isotypic L.coaction ≃ₗ[ℂ] (M) ⊗[ℂ] (W),
      ∀ v, (ev) (f v) = (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ v : U) := by
  letI := cW
  letI := cU
  let χ := Q.noncompactDeterminantCharacter hA hB
  let σ := characterTwistLeviType χ τ
  have hquot := C.compactPair_nilradical_equiv_determinantTwist T hT
    (ξ + C.noncompactShift) x hx hxH hxN τ ξ hτ rfl
  let e : (W) ≃ₗ[ℂ] (Fin σ.dim → ℂ) := Classical.choose hquot
  have he : e.toLinearMap.rTensor B ∘ₗ (cW).coact = σ.action.coact ∘ₗ e.toLinearMap :=
    Classical.choose_spec hquot
  letI : FiniteDimensional ℂ (W) := e.symm.finiteDimensional
  have hs := Q.compactType_nilradicalCoinvariants_simple_of_connected hA hB T
    C.ambientConnected hT C.realAdjoint bT hp
  let j : (M) ⊗[ℂ] (W) ≃ₗ[ℂ] LinearMap.range (ev) :=
    RationalComodule.evaluationEquiv (B := B) («U» := (W)) (V := (U)) hB hs
  have hj : LinearMap.range (ev) = σ.isotypic («W» := (U)) (cU) := by
    simpa only using (ProperThetaStableParabolic.range_evaluation_eq_levi_isotypic_of_equiv hB σ
      («U» := (W)) («W» := (U))
      (Q.compactOppositeNilradicalCoinvariantCoaction hA hB (OT))
      (Q.compactOppositeDeterminantLeviCoaction hA hB L) e he)
  let f : τ.isotypic L.coaction ≃ₗ[ℂ] σ.isotypic («W» := (U)) (cU) :=
    Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ
  let k : σ.isotypic («W» := (U)) (cU) ≃ₗ[ℂ] LinearMap.range (ev) :=
    LinearEquiv.ofEq (σ.isotypic («W» := (U)) (cU)) (LinearMap.range (ev)) hj.symm
  refine ⟨f.trans (k.trans j.symm), fun v ↦ ?_⟩
  exact congrArg Subtype.val (j.apply_symm_apply (k (f v)))

-- Temporary dependency inspection during verification.
#print axioms ClassicalFPP.BottomLayerCartan.exists_bottomLayerTensorEquiv_inducingIsotypic
#print axioms ClassicalFPP.BottomLayerCartan.compactPair_nilradical_equiv_determinantTwist
#print axioms ClassicalFPP.ProperThetaStableParabolic.compactType_nilradicalCoinvariants_simple_of_connected
#print axioms ClassicalFPP.RationalComodule.evaluationEquiv
#print axioms ClassicalFPP.ProperThetaStableParabolic.range_evaluation_eq_levi_isotypic_of_equiv
#print axioms ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerInducingIsotypicEquiv
#print axioms ClassicalFPP.ProperThetaStableParabolic.compactBottomLayerInducingIsotypicEquiv_form

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Nondegeneracy of the inducing form restricts to a matched Levi
isotypic space, in the universe of the original inducing module. -/
theorem inducingIsotypic_nondegenerate_of_matchedCompact
    (E : FiniteCoalgebraDecomposition B)
    (φ : (⋀[ℂ]^Q.degree Q.compactOppositeNilradical) ≃ₗ[ℂ] ℂ)
    (bL : L.InvariantHermitianForm γL) (hbL : bL.toForm.Nondegenerate)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hT : T.IsIrreducible) (x : T.V) (hx : x ≠ 0)
    (hxH : ∀ s : D.h, T.action (s : P.k) x = (ξ + C.noncompactShift) s • x)
    (hxN : ∀ y : positiveRootSubalgebra D.h D.positiveElement, T.action (y : P.k) x = 0)
    (bT : T.InvariantHermitianForm γK) (hp : ∀ x : T.V, x ≠ 0 → 0 < (bT.toForm x x).re) :
    (bL.toForm.domRestrict₁₂ (τ.isotypic L.coaction) (τ.isotypic L.coaction)).Nondegenerate := by
  letI := E.decidable
  letI := PairHecke.enoughProjectives E.summand E.internal E.finite
    (Q.compactLieAtLeviGroup_preservesBracket hA)
  letI := PairHecke.enoughProjectives E.summand E.internal E.finite
    (Q.compactOppositeParabolicPair_preservesBracket hA hB)
  obtain ⟨f, hf⟩ := C.exists_bottomLayerTensorEquiv_inducingIsotypic L T φ τ ξ hτ hT x hx hxH hxN bT hp
  let b := Q.compactBottomLayerCoefficientSourceForm hA hB C.realAdjoint L φ bL
  let a := (b.comp (ev)).compl₂ (ev)
  have ha : a.Nondegenerate := Q.compactBottomLayerCoefficientTensor_nondegenerate
    E.summand E.internal hA hB E.trivial E.trivial_eq L T C.realAdjoint φ bL bT hp
    C.ambientConnected hT hbL
  have hform (v w : τ.isotypic L.coaction) :
      a (f v) (f w) = bL.toForm (v : L.V) (w : L.V) := by
    change b ((ev) (f v)) ((ev) (f w)) = _
    have heval : b ((ev) (f v)) ((ev) (f w)) =
        b (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ v : U)
          (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ w : U) :=
      congrArg₂ (fun x y : U ↦ b x y) (hf v) (hf w)
    trace "matched tensor: evaluation transported"
    have hcoeff :
        b (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ v : U)
          (Q.compactBottomLayerInducingIsotypicEquiv hA hB L φ τ w : U) =
        bL.toForm (v : L.V) (w : L.V) :=
      Q.compactBottomLayerInducingIsotypicEquiv_form hA hB L φ τ C.realAdjoint bL v w
    trace "matched tensor: coefficient form identified"
    exact heval.trans hcoeff
  constructor
  · intro v hv
    have hz : f v = 0 := ha.1 (f v) (fun w ↦ by
      have he : a (f v) w = a (f v) (f (f.symm w)) :=
        congrArg (fun z : (M) ⊗[ℂ] (W) ↦ a (f v) z) (f.apply_symm_apply w).symm
      exact he.trans ((hform v (f.symm w)).trans (hv (f.symm w))))
    exact f.injective (hz.trans f.map_zero.symm)
  · intro v hv
    have hz : f v = 0 := ha.2 (f v) (fun w ↦ by
      have he : a w (f v) = a (f (f.symm w)) (f v) :=
        congrArg (fun z : (M) ⊗[ℂ] (W) ↦ a z (f v)) (f.apply_symm_apply w).symm
      exact he.trans ((hform (f.symm w) v).trans (hv (f.symm w))))
    exact f.injective (hz.trans f.map_zero.symm)

/-- For every dominant determinant shift, the nondegenerate inducing
form has a nondegenerate restriction to the corresponding Levi type. -/
theorem inducingIsotypic_nondegenerate_of_dominantShift
    (E : FiniteCoalgebraDecomposition B)
    (bL : L.InvariantHermitianForm γL) (hbL : bL.toForm.Nondegenerate)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hd : C.compactDominant (ξ + C.noncompactShift)) :
    (bL.toForm.domRestrict₁₂ (τ.isotypic L.coaction) (τ.isotypic L.coaction)).Nondegenerate := by
  obtain ⟨δ, hδ⟩ := C.exists_compactType_of_dominant_determinantShift τ ξ hτ hd E
  let T := P.compactTypePairLift hA δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨bT, hp⟩ := C.compactTypePairLift_exists_positive_reference δ _ hδ hd.1
  obtain ⟨x, hx, hxH, hxN⟩ := P.compactTypePairLift_highest hA D δ _ hδ
  let R := Q.compactOppositeNilradical
  let W₀ := ⋀[ℂ]^Q.degree R
  letI : FiniteDimensional ℂ W₀ :=
    Module.Finite.of_basis ((Module.finBasis ℂ R).exteriorPower Q.degree)
  obtain ⟨φ⟩ : Nonempty (W₀ ≃ₗ[ℂ] ℂ) := by
    apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    rw [exteriorPower.finrank_eq, Q.finrank_compactOppositeNilradical hA hB,
      Nat.choose_self, Module.finrank_self]
  exact C.inducingIsotypic_nondegenerate_of_matchedCompact L T E φ bL hbL τ ξ hτ
    (P.compactTypePairLift_irreducible hA δ) x hx hxH hxN bT hp

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A matched coefficient tensor admits a linear lift with the original
Levi form as its exact pairing whenever its lift into the selected source
has the canonical quotient pairing. The quotient form can be fixed
before the compact type is varied. -/
theorem exists_calibrated_inducingLift_of_tensorLift
    {V : Type u} [AddCommGroup V] [Module ℂ V] {X : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q L X)
    (hred : IsLinearlyReductive.{u} A)
    (H : X.toGKModule.InvariantHermitianForm (P.pairCoordinatesConjugation C.realAdjoint))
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
      (∀ v, linearMap F.quotient (f v) ∈ δ.isotypic X.compactAction) ∧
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
    refine (congrArg₂ (fun x y : V ↦ H.toForm x y) hv hw).trans ?_
    have hs : H.toForm ((r : ℂ) • x) ((r : ℂ) • y) =
        ((r : ℂ) * (r : ℂ)) * H.toForm x y := by
      simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal, RingHom.id_apply]
      ring
    rw [hs, hxy, ← mul_assoc, hr, one_mul]

/-- Evaluating the universe lift of an original compact type on a full
compact pair gives the original full isotypic subspace. -/
theorem compactLift_homTensorEvaluation_range
    (δ : CompactType A₀) (Y : GKModule.{u} (P.compactLiePair hA)) :
    LinearMap.range (homTensorEvaluation (P.compactTypePairLift hA δ) Y) =
      δ.isotypic Y.coaction := by
  let T₀ := P.compactTypePairLift hA δ
  let e : T₀.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI := δ.action
  letI := T₀.coaction
  letI := Y.coaction
  let σ : LeviCompactType A := ⟨δ.dim, δ.action, δ.simple⟩
  rw [range_homTensorEvaluation_eq_rationalEvaluation T₀ Y (P.compactLiePair_full hA)]
  exact ProperThetaStableParabolic.range_evaluation_eq_levi_isotypic_of_equiv hA σ
    T₀.coaction Y.coaction e (transportHom δ.action e).map_coact

end ClassicalFPP.BottomLayerCartan
