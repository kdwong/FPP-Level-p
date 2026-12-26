import ClassicalFPP.SelectedCompactTypeHom
import ClassicalFPP.ComparisonImageBottomLayerPairing
import ClassicalFPP.CompactTypePairLift
import ClassicalFPP.CompactReferenceForms
import ClassicalFPP.RealPointHermitianPairForm

noncomputable section

set_option maxHeartbeats 800000

open CategoryTheory Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {d : CompactWeightData P}
  (C : BottomLayerCartan d Q) (δ : CompactType A₀)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "T" => P.compactTypePairLift C.ambientPoints δ
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion C.ambientPoints)
  (P.compactLiePair_adjoint C.ambientPoints)
local notation:max "M" Y:arg => @Hom ℂ A (Fin δ.dim → ℂ) (GKModule.V Y) _ _ _ _ _ _ δ.action _ _
  (GKModule.coaction Y)

theorem compactLift_postcompose_bijective
    {Y Y' : GKModule.{u} P.pairCoordinates} (a : Y ⟶ Y')
    (ha : letI := δ.action; letI := Y.coaction; letI := Y'.coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines a)))) :
    Function.Bijective (fun f : T ⟶ (R).obj Y ↦ f ≫ (R).map a) := by
  letI := δ.action
  letI := Y.coaction
  letI := Y'.coaction
  let e := C.compactLiftHomEquiv δ Y
  let e' := C.compactLiftHomEquiv δ Y'
  let p := postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines a))
  have he (f : T ⟶ (R).obj Y) : e' (f ≫ (R).map a) = p (e f) :=
    Hom.ext (fun _ ↦ rfl)
  constructor
  · intro f g h
    apply e.injective
    apply ha.injective
    exact (he f).symm.trans ((congrArg e' h).trans (he g))
  · intro f
    obtain ⟨g, hg⟩ := ha.surjective (e' f)
    exact ⟨e.symm g, e'.injective ((he _).trans ((congrArg p (e.apply_symm_apply g)).trans hg))⟩

/-- Hermiticity of the selected inducing Levi module gives Hermiticity
of the ambient irreducible through its actual prescribed compact type. -/
theorem isHermitian_of_prescribedLeviForm
    (X : HarishChandraAction P V) (hX : X.IsIrreducible) (hocc : δ.Occurs X.compactAction)
    (Z : GKModule.{u} Q.leviPair) (S : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hm : letI := δ.action; letI := S.source.coaction; letI := X.compactAction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.inclusion))) ∧
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient))))
    (bT : (T).InvariantHermitianForm (P.compactLiePairConjugation C.ambientPoints C.realAdjoint))
    (hp : ∀ t : (T).V, t ≠ 0 → 0 < (bT.toForm t t).re)
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
    (hbZ : bZ.toForm.Nondegenerate) :
    X.IsHermitian := by
  letI := δ.action
  letI := X.compactAction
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
  have hocc' : ∃ f : T ⟶ (R).obj X.toGKModule, f ≠ 0 := by
    obtain ⟨f, hf⟩ := hocc
    let ψ := C.compactLiftHomEquiv δ X.toGKModule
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
  exact ⟨HarishChandraAction.InvariantHermitianForm.ofPairForm X C.realAdjoint H, hH⟩

/-- The Levi-to-ambient Hermiticity implication for the prescribed type
uses the positive reference form supplied by the original compact pair. -/
theorem isHermitian_of_prescribedLeviForm_of_real_weight
    (X : HarishChandraAction P V) (hX : X.IsIrreducible) (hocc : δ.Occurs X.compactAction)
    (Z : GKModule.{u} Q.leviPair) (S : BottomLayerSubquotient Q Z X)
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (param : Module.Dual ℂ Q.C.h) (hχ : Q.HasLeviInfinitesimalCharacter Z param)
    (τ : LeviCompactType B) (ξ : C.Weight)
    (hτ : C.IsLeviHighestWeight τ ξ) (hτocc : τ.Occurs Z.coaction)
    (hδ : d.IsHighestWeight δ (ξ + C.noncompactShift))
    (hm : letI := δ.action; letI := S.source.coaction; letI := X.compactAction
      letI := (Q.rightCohomologicalInduction Q.degree Z).coaction
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.inclusion))) ∧
      Function.Bijective (postcompose (U := Fin δ.dim → ℂ) (toComoduleHom (morphism_intertwines S.quotient))))
    (hreal : C.IsRealWeight (ξ + C.noncompactShift))
    (bZ : Z.InvariantHermitianForm (Q.leviPairConjugation C.realAdjoint))
    (hbZ : bZ.toForm.Nondegenerate) :
    X.IsHermitian := by
  obtain ⟨bT, hp⟩ := C.compactTypePairLift_exists_positive_reference δ (ξ + C.noncompactShift) hδ hreal
  exact C.isHermitian_of_prescribedLeviForm δ X hX hocc Z S Eₐ Eₗ param hχ τ ξ
    hτ hτocc hδ hm bT hp bZ hbZ

end ClassicalFPP.BottomLayerCartan
