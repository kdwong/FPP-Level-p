import ClassicalFPP.SelectedGeneratorHermitianDescent
import ClassicalFPP.CompactPostcomposition
import ClassicalFPP.LieRestrictionTensor
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option quotPrecheck false

namespace ClassicalFPP.ABPTV.BottomLayerSubquotient

universe u

open Representations LieAlgebra Langlands.RealCoveringGroups

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {X : Langlands.HarishChandra.HC.{u} ρX.pair} {Z : Representations.{u} Q.leviPair}
  (S : ABPTV.BottomLayerSubquotient Q Z X)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "R" => restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)
local notation "γ" => P.pairCoordinatesConjugation C.realAdjoint
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] g₀)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A form descends to the irreducible quotient if a copy of the
prescribed type generates the source and is nondegenerate, and if
the quotient is injective on the multiplicity space of that type. -/
theorem kernel_eq_leftRadical_of_generator_hc
    (hred : IsLinearlyReductive.{u} A) (hX : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible)
    (δ : CompactType A₀)
    (j : P.compactTypePairLift hA δ ⟶ (R).obj S.source)
    (hq : letI := δ.action; letI := S.source.coaction; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Function.Injective (postcompose («U» := Fin δ.dim → ℂ)
        (toComoduleHom (morphism_intertwines S.quotient))))
    (hgen : Submodule.span ℂ
      (Set.range fun d : U × (P.compactTypePairLift hA δ).V ↦
        UniversalEnvelopingAlgebra.lift ℂ S.source.action d.1 (linearMap j d.2)) = ⊤)
    (H : S.source.InvariantHermitianForm γ)
    (hnd : ((H.toForm.comp (linearMap (P := P.compactLiePair hA) j)).compl₂
      (linearMap (P := P.compactLiePair hA) j)).Nondegenerate) :
    ∀ x : S.source.V, linearMap S.quotient x = 0 ↔
      ∀ y : S.source.V, H.toForm x y = 0 := by
  let T := P.compactTypePairLift hA δ
  let j₀ : T.V →ₗ[ℂ] S.source.V := linearMap (P := P.compactLiePair hA) j
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  letI : Nontrivial (Fin δ.dim → ℂ) := δ.simple.1
  letI : Nontrivial T.V := e.toEquiv.nontrivial
  let hK := P.compactLiePair_preservesBracket hA
  let b := H.restrictLie P.k.incl Subtype.val_injective (P.compactLiePair_inclusion hA)
    (P.compactLiePair_adjoint hA) P.compactLieConjugation (fun _ ↦ rfl)
  have hs : letI := T.coaction; ∀ N : TauCeti.Subcomodule ℂ A T.V, N = ⊥ ∨ N = ⊤ :=
    P.compactTypePairLift_simple hA δ
  have hq' : letI := T.coaction; letI := ((R).obj S.source).coaction
      letI := ((R).obj (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X)).coaction
      Function.Injective (postcompose («U» := T.V)
        (toComoduleHom (morphism_intertwines ((R).map S.quotient)))) := by
    have he : T.coaction = transport δ.action e :=
      P.compactRationalModule_coaction hA _
    have hr (Y : Representations.{u} P.pairCoordinates) :
        ((R).obj Y).coaction = Y.coaction :=
      restrictLieFunctor_coaction P.k.incl (P.compactLiePair_inclusion hA)
        (P.compactLiePair_adjoint hA) Y
    exact postcompose_injective_transport δ.action e he (hr S.source)
      (hr (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X))
      (toComoduleHom (morphism_intertwines S.quotient)) hq
  have hne : H.toForm ≠ 0 := by
    intro hz
    obtain ⟨t, ht⟩ := exists_ne (0 : T.V)
    apply ht
    apply hnd.1
    intro v
    change H.toForm (j₀ t) (j₀ v) = 0
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  have hX₀ : (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).IsIrreducible := hX
  apply H.kernel_eq_leftRadical_of_enveloping_generation hA P.preservesBracket hX₀ hne
    S.quotient S.surjective (Set.range j₀)
  · apply top_unique
    rw [← hgen]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, v⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨a, ⟨j₀ v, v, rfl⟩⟩, rfl⟩
  · rintro _ ⟨v, rfl⟩ x hx
    exact b.orthogonal_to_quotient_kernel_of_injective_multiplicity hA hK hred j
      ((R).map S.quotient) hs hq' hnd x hx v

end ClassicalFPP.ABPTV.BottomLayerSubquotient
