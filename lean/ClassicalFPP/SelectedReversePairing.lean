import ClassicalFPP.PairHermitianMultiplicity
import ClassicalFPP.ComparisonImageOccurrence
import ClassicalFPP.ComparisonImageBottomLayerPairing
import ClassicalFPP.RightInductionPBWAction
import ClassicalFPP.NormalizedCohomologicalHermitianDual
import ClassicalFPP.SectionFourRelativeNormalizedInduction
import ClassicalFPP.AlgebraicHermitianScalarUniqueness

noncomputable section

set_option maxHeartbeats 1050000

open CategoryTheory Opposite WithConv Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.PairHecke ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct ComplexConjugate

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation "γP" => P.pairCoordinatesConjugation C.realAdjoint
local notation "γL" => Q.leviPairConjugation C.realAdjoint
local notation "Dₐ" => restrictedHermitianDualFunctor γP C.ambientPoints P.preservesBracket

/-- One nonzero compact map back to the prescribed type suffices for
the reverse pairing test, provided the radical quotient retains all
maps from the prescribed type. -/
theorem exists_reverse_pairing_of_compactPBWAction
    {Y N : Representations.{u} P.pairCoordinates} (p : Y ⟶ N)
    (H : N.InvariantHermitianForm γP) (hH : H.toForm.Nondegenerate)
    (μ : C.Weight) (hδ : d.IsHighestWeight δ μ) (hμ : C.IsRealWeight μ)
    (hp : Function.Bijective (fun f : T ⟶ (R).obj Y ↦ f ≫ (R).map p))
    (W : Representations.{u} (P.compactLiePair C.ambientPoints)) (f : W ⟶ (R).obj Y)
    (n : ℕ)
    (β : T ⟶ tensorProduct W ((R).obj (envelopingPBWPair P.pairCoordinates
      P.preservesBracket C.ambientPoints P.adjoint_differential n)) C.ambientPoints)
    (hb : β ≫ Q.compactHom_envelopingPBWAction C.ambientPoints n f ≠ 0) :
    ∃ (e : T ⟶ (R).obj Y) (a : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀))
      (w : W.V) (t : (T).V),
      (H.pullback p).toForm (linearMap e t)
        (UniversalEnvelopingAlgebra.lift ℂ Y.action a (linearMap f w)) ≠ 0 := by
  let hC := C.ambientPoints
  let b := β ≫ Q.compactHom_envelopingPBWAction hC n f
  have hb' : b ≫ (R).map p ≠ 0 :=
    fun hz ↦ hb (hp.injective (hz.trans CategoryTheory.Limits.zero_comp.symm))
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv ULift.moduleEquiv.symm
  letI : Projective T := projective_of_full_compact (P.compactLiePair_full hC)
    C.ambient_isLinearlyReductive T
  let Hₖ := H.restrictLie P.k.incl Subtype.val_injective
    (P.compactLiePair_inclusion hC) (P.compactLiePair_adjoint hC) P.compactLieConjugation (fun _ ↦ rfl)
  obtain ⟨bT, hbT⟩ := C.compactTypePairLift_exists_positive_reference δ μ hδ hμ
  obtain ⟨e, t, u, hu⟩ := exists_nonzero_pairing_of_compact_map
    (P.compactLiePairConjugation hC C.realAdjoint) hC (P.compactLiePair_preservesBracket hC)
    (P.compactTypePairLift_irreducible hC δ) Hₖ hH bT
    (nondegenerate_of_diagonal_positive bT.toForm hbT) (b ≫ (R).map p) hb'
  obtain ⟨e₀, he₀⟩ := hp.surjective e
  by_contra! hzero
  apply hu
  rw [← he₀]
  let v := linearMap β u
  change (H.pullback p).toForm (linearMap e₀ t)
    (linearMap (Q.compactHom_envelopingPBWAction hC n f) v) = 0
  let actionOnTensors := linearMap (Q.compactHom_envelopingPBWAction hC n f)
  let L := ((H.pullback p).toForm (linearMap e₀ t)).comp actionOnTensors
  induction v using TensorProduct.induction_on with
  | zero => exact L.map_zero
  | tmul w a =>
      rw [Q.compactHom_envelopingPBWAction_apply]
      exact hzero e₀ _ w t
  | add v w hv hw =>
      exact (L.map_add v w).trans ((congrArg₂ (· + ·) hv hw).trans (add_zero _))

end ClassicalFPP.BottomLayerCartan
