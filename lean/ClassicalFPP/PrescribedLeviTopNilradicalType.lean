import ClassicalFPP.CompactNilradicalQuotientSection
import ClassicalFPP.CompactQuotientLeviExistence
import ClassicalFPP.CompactTypeDescent
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.TopNilradicalLeviCocycles
import ClassicalFPP.LeviHighestWeightComparison

noncomputable section

open TauCeti.Comodule ClassicalFPP.LieCochain ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open ClassicalFPP.SectionFour (characterTwistLeviType)
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.BottomLayerCartan

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q) (M : Representations.{u} P.pairCoordinates)

local notation "N" => P.k.comap Q.u.incl
local notation "R" => Q.noncompactRadicalDegree
local notation "hB" => C.leviPoints
local notation "hC" => C.ambientPoints
local notation "χ" => Q.noncompactDeterminantCharacter hC hB
set_option hygiene false in
local notation "Y" =>
  (show Representations.{u} Q.ambientPair from Representations.restrictCompact Q.compactPairRestriction M)
local notation "J" => Q.nilradicalComplexAtLevi hB (Y)

set_option maxHeartbeats 2200000 in
/-- An occurring compact type supplies the prescribed determinant-untwisted
Levi type in the top filtered cocycles. -/
theorem exists_compactLeviType_in_topNilradicalCocycles_pair_with_evaluation
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (a : letI := δ.action; letI := M.coaction
      Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin δ.dim → ℂ) M.V)
    (ha : letI := δ.action; letI := M.coaction; a.toLinearMap ≠ 0) :
    ∃ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ ∧
      μ = ξ + C.noncompactShift ∧
      letI := δ.action
      letI := M.coaction
      letI := τ.action
      letI := ((J).term (0 + R)).coaction
      ∃ (g : (Fin τ.dim → ℂ) →ₗ[ℂ] (Fin δ.dim → ℂ))
        (φ : (⋀[ℂ]^R (Q.u ⧸ (N).toSubmodule)) ≃ₗ[ℂ] ℂ)
        (f : Hom ℂ B (Fin τ.dim → ℂ) ((J).term (0 + R)).V),
        Function.Injective g ∧ Function.Injective f ∧
        (∀ v, f v ∈ Q.nilradicalCochainFiltration hB (Y) (0 + R) R ∧
          (J).d (0 + R) (f v) = 0) ∧
        ∀ v t, mixedCochainRestriction (N).incl.toLinearMap Q.transverseRadicalSection 0 R
          (Q.nilradicalCochainEval hB (Y) (0 + R) (f v)) 0 t = φ t • a (g v) := by
  let T := P.compactTypePairLift hC δ
  let eδ : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  let _ : FiniteDimensional ℂ T.V := Module.Finite.equiv eδ.symm
  let OT := Q.compactOppositeTypeCoefficient hC hB T
  let W := Q.CompactOppositeNilradicalCoinvariants hC hB OT
  let _ := Q.compactOppositeNilradicalCoinvariantCoaction hC hB OT
  have hT := P.compactTypePairLift_irreducible hC δ
  obtain ⟨w, hw, hcart, hpos⟩ := P.compactTypePairLift_highest hC D δ μ hδ
  obtain ⟨τ, ξ, hτ, hshift, e, he⟩ :=
    C.compactPair_exists_determinantUntwistedLeviType T hT μ w hw hcart hpos
  refine ⟨τ, ξ, hτ, hshift, ?_⟩
  have hg := C.compactType_grading_of_highestWeight T hT μ w hw hcart hpos
  obtain ⟨s, hs, _, hN⟩ := Q.exists_compactType_nilradicalSection_of_grading hC hB T
    C.ambientConnected hT (μ C.compactGrading) hg.1 hg.2.2 hg.2.1
  let _ := δ.action
  let _ := M.coaction
  have hai := simple_hom_injective δ.action M.coaction δ.simple.2 a ha
  let _ := (characterTwistLeviType (χ) τ).action
  let _ : TauCeti.Comodule ℂ B T.V := OT.coaction
  let _ : TauCeti.Comodule ℂ B M.V := (Y).coaction
  have ht : T.coaction = transport δ.action eδ :=
    P.compactRationalModule_coaction hC (transport δ.action eδ)
  let _ := transport δ.action eδ
  let a₀ := a.comp (transportHom δ.action eδ)
  let _ : TauCeti.Comodule ℂ (ℂ ⊗[ℝ] A₀) T.V := T.coaction
  let a' : Hom ℂ (ℂ ⊗[ℝ] A₀) T.V M.V :=
    homAlongCoaction ht.symm (rfl : M.coaction = M.coaction) a₀
  let r := Q.compactPairRestriction.coordinate.toCoalgHom
  have ho : OT.coaction = corestrictRationalComodule r T.coaction :=
    (Representations.inflate_coaction (LieSubalgebra.incl (Q.oppositeParabolic.comap P.k.incl))
      (Q.compactOppositeParabolicPair_inclusion hC hB)
      (Q.compactOppositeParabolicPair_adjoint hC hB)
      (Representations.restrictCompact (Q.compactLiePairRestriction hC) T)).trans
      (Representations.restrictCompact_coaction (Q.compactLiePairRestriction hC) T)
  have hy : (Y).coaction = corestrictRationalComodule r M.coaction :=
    Representations.restrictCompact_coaction Q.compactPairRestriction M
  let b : Hom ℂ B T.V M.V := homAlongCoaction ho.symm hy.symm (corestrictHom r a')
  let e₁ : Hom ℂ B (Fin τ.dim → ℂ) W := ⟨e.toLinearMap, he⟩
  let f : Hom ℂ B (Fin τ.dim → ℂ) M.V := b.comp (s.comp e₁)
  have hfi : Function.Injective f := by
    change Function.Injective (fun v ↦ a (eδ (s (e v))))
    exact (hai.comp eδ.injective).comp (hs.comp e.injective)
  have hF (x : N) (v : Fin τ.dim → ℂ) : (Y).action (Q.u.incl x) (f v) = 0 := by
    let z := Q.compactRadicalCompactIncl x
    let t := P.compactTangentEquiv z
    let u := s (e v)
    have hu : T.action z u = 0 := hN x (e v)
    have h := differential_natural t a' u
    have hd := LinearMap.congr_fun (T.differential t) u
    have hv : T.action ((P.compactLiePair hC).inclusion t) u = 0 :=
      (congrArg (fun y ↦ T.action y u) (P.pairInclusion_compactTangentEquiv hC z)).trans hu
    have hi := DFunLike.congr_fun (P.compactLiePair_inclusion hC) t
    have hTg : P.pairCoordinates.inclusion t = Q.u.incl x :=
      hi.symm.trans (congrArg P.k.incl (P.pairInclusion_compactTangentEquiv hC z))
    change M.action (Q.u.incl x) (b (s (e₁ v))) = 0
    have hbu : b (s (e₁ v)) = a' u := rfl
    rw [hbu, ← hTg]
    exact (LinearMap.congr_fun (M.differential t) (a' u)).trans
      (h.trans ((congrArg a'.toLinearMap (hd.symm.trans hv)).trans a'.toLinearMap.map_zero))
  obtain ⟨φ, z, hzi, hz, hze⟩ :=
    Q.exists_topNilradicalCocycleMap_of_twistedMap_with_evaluation hC hB (Y) τ.action f hfi hF
  refine ⟨eδ.toLinearMap.comp (s.comp e₁).toLinearMap, φ, z,
    eδ.injective.comp (hs.comp e.injective), hzi, hz, ?_⟩
  intro v t
  exact hze v t

/-- An occurring compact type yields a cocycle with the prescribed shift. -/
theorem exists_compactLeviType_in_topNilradicalCocycles_pair
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs M.coaction) :
    ∃ (τ : LeviCompactType B) (ξ : C.Weight), C.IsLeviHighestWeight τ ξ ∧
      μ = ξ + C.noncompactShift ∧
      letI := τ.action
      letI := ((J).term (0 + R)).coaction
      ∃ f : Hom ℂ B (Fin τ.dim → ℂ) ((J).term (0 + R)).V,
        Function.Injective f ∧ ∀ v, f v ∈ Q.nilradicalCochainFiltration hB (Y) (0 + R) R ∧
          (J).d (0 + R) (f v) = 0 := by
  obtain ⟨a, ha⟩ := hocc
  obtain ⟨τ, ξ, hτ, hs, _, _, f, _, hi, hf, _⟩ :=
    C.exists_compactLeviType_in_topNilradicalCocycles_pair_with_evaluation M δ μ hδ a ha
  exact ⟨τ, ξ, hτ, hs, f, hi, hf⟩

/-- An occurring shifted compact type supplies a top cocycle for the
specified compact Levi type of the inverse-shifted highest weight. -/
theorem exists_prescribedLeviType_in_topNilradicalCocycles_pair
    (δ : CompactType A₀) (μ : C.Weight) (hδ : D.IsHighestWeight δ μ)
    (hocc : δ.Occurs M.coaction)
    (τ : LeviCompactType B) (ξ : C.Weight) (hτ : C.IsLeviHighestWeight τ ξ)
    (hshift : μ = ξ + C.noncompactShift) :
    letI := τ.action
    letI := ((J).term (0 + R)).coaction
    ∃ f : Hom ℂ B (Fin τ.dim → ℂ) ((J).term (0 + R)).V,
      Function.Injective f ∧ ∀ v, f v ∈ Q.nilradicalCochainFiltration hB (Y) (0 + R) R ∧
        (J).d (0 + R) (f v) = 0 := by
  obtain ⟨σ, ζ, hσ, hζ, f, hfi, hf⟩ :=
    C.exists_compactLeviType_in_topNilradicalCocycles_pair M δ μ hδ hocc
  have he : ξ = ζ := add_right_cancel (hshift.symm.trans hζ)
  letI := τ.action
  letI := σ.action
  letI := ((J).term (0 + R)).coaction
  obtain ⟨e, heq⟩ := C.exists_rationalEquiv_of_same_leviHighestWeight τ.simple σ.simple ζ
    (he ▸ hτ) hσ
  let j : Hom ℂ B (Fin τ.dim → ℂ) (Fin σ.dim → ℂ) := ⟨e.toLinearMap, heq⟩
  exact ⟨f.comp j, hfi.comp e.injective, fun v ↦ hf (j v)⟩

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

end ClassicalFPP.BottomLayerCartan
