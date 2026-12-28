import ClassicalFPP.PrescribedBottomLayerHermiticity
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCRealPointHermitianPairForm

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation:max "M" Y:arg => @Hom ℂ A (Fin δ.dim → ℂ) (Langlands.HarishChandra.GK.V Y) _ _ _ _ _ _ δ.action _ _
  (Representations.coaction Y)

/-- Hermiticity of the selected inducing Levi module gives Hermiticity
of the ambient irreducible through its actual prescribed compact type. -/
theorem isHermitian_of_prescribedLeviForm_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (S : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hm : letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.inclusion))) ∧
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient))))
    (bT : (T).InvariantHermitianForm (P.compactLiePairConjugation C.ambientPoints C.realAdjoint))
    (hp : ∀ t : (T).V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
    (hbZ : bZ.toForm.Nondegenerate) :
    ABPTV.IsHermitian (P := P) ρX X := by
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let e : (T).V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ (T).V := Module.Finite.equiv e.symm
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite Q.ambient_preservesBracket
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactOppositeParabolicPair_preservesBracket C.ambientPoints C.leviPoints)
  letI := PairHecke.enoughProjectives Eₗ.summand Eₗ.internal Eₗ.finite
    (Q.compactLieAtLeviGroup_preservesBracket C.ambientPoints)
  have hsimple := P.compactTypePairLift_simple C.ambientPoints δ
  have hocc' : ∃ f : T ⟶ (R).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X), f ≠ 0 := by
    obtain ⟨f, hf⟩ := hocc
    let ψ := C.compactLiftHomEquiv δ (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)
    have hn : ψ.symm f ≠ 0 := fun hz ↦
      hf (congrArg Hom.toLinearMap (ψ.symm.injective (hz.trans ψ.symm.map_zero.symm)))
    exact ⟨ψ.symm f, hn⟩
  obtain ⟨v, hv, hcart, hpos⟩ := P.compactTypePairLift_highest C.ambientPoints d δ _ hδ
  have hdetLine := Q.compactOppositeDeterminantScalarEquiv_nonempty C.ambientPoints C.leviPoints
  obtain ⟨φ⟩ := hdetLine
  have hselectedPairing := Q.exists_selectedQuotient_pairing_of_shifted_highestWeight
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite C.ambientPoints C.leviPoints
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq Z C.realAdjoint bZ φ C S.inclusion S.quotient
    S.injective hX C.ambient_isLinearlyReductive param hχ τ ξ hτ hτocc (T)
    (P.compactTypePairLift_irreducible C.ambientPoints δ) v hv hcart hpos bT hp hsimple hocc'
    (C.compactLift_postcompose_bijective δ S.inclusion hm.1).surjective
    (C.compactLift_postcompose_bijective δ S.quotient hm.2) hbZ
  obtain ⟨_, H, hH, _⟩ := hselectedPairing
  exact ⟨ABPTV.InvariantHermitianForm.ofPairForm X C.realAdjoint H, hH⟩

/-- The Levi-to-ambient Hermiticity implication for the prescribed type
uses the positive reference form supplied by the original compact pair. -/
theorem isHermitian_of_prescribedLeviForm_of_real_weight_hc
    (X : Langlands.HarishChandra.HC.{u} ρX.pair) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction)
    (Z : Representations.{u} Q.leviPair) (S : ABPTV.BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hm : letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.inclusion))) ∧
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient))))
    (hreal : C.IsRealWeight (ξ + C.noncompactShift))
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
    (hbZ : bZ.toForm.Nondegenerate) :
    ABPTV.IsHermitian (P := P) ρX X := by
  obtain ⟨bT, hp⟩ := C.compactTypePairLift_exists_positive_reference δ (ξ + C.noncompactShift) hδ hreal
  exact C.isHermitian_of_prescribedLeviForm_hc δ X hX hocc Z S Eₐ Eₗ param hχ τ ξ
    hτ hτocc hδ hm bT hp bZ hbZ

end ClassicalFPP.BottomLayerCartan
