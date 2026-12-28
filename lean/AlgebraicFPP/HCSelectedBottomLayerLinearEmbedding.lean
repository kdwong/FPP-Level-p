import ClassicalFPP.SelectedBottomLayerLinearEmbedding
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedBottomLayerIsotypic

noncomputable section

open CategoryTheory LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q) {X : Langlands.HarishChandra.HC.{u} ρX.pair}
  {L : Representations.{u} Q.leviPair} (F : ABPTV.BottomLayerSubquotient Q L X)

local notation "A" => ℂ ⊗[ℝ] A₀

local instance {S U W : Type*} [CommRing S] [HopfAlgebra ℂ S]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]
    [TauCeti.Comodule ℂ S U] [TauCeti.Comodule ℂ S W] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ S U W) := Module.addCommMonoidToAddCommGroup ℂ

/-- An injection on the two multiplicity spaces gives an injection of the
full isotypic spaces into the actual selected bottom layer, provided the
highest weights differ by the noncompact shift. -/
theorem ABPTV.BottomLayerSubquotient.exists_isotypicEmbedding_of_multiplicityInjection
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hchar : Q.HasLeviInfinitesimalCharacter L lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hm : letI := τ.action; letI := L.coaction
      letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      ∃ m : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V →ₗ[ℂ]
          TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) X.obj.V, Function.Injective m) :
    ∃ j : τ.isotypic L.coaction →ₗ[ℂ] δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction,
      Function.Injective j ∧
        ∀ v, (j v : X.obj.V) ∈ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  letI := τ.action
  letI := L.coaction
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let U := Fin τ.dim → ℂ
  let W := Fin δ.dim → ℂ
  let H := TauCeti.Comodule.Hom ℂ B U L.V
  let K := TauCeti.Comodule.Hom ℂ A W X.obj.V
  letI : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  letI : Module.Flat ℂ K := Module.Flat.of_free
  obtain ⟨m, hm⟩ := hm
  have hdim : Module.finrank ℂ U ≤ Module.finrank ℂ W := by
    simpa only [U, W, Module.finrank_pi, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
      C.leviType_dim_le_of_shifted_highestWeight δ τ ξ hδ hτ
  obtain ⟨r, hr⟩ := (finrank_le_iff_exists_linearMap (R := ℂ) (M := U) (M' := W)).mp hdim
  let E : H ⊗[ℂ] U ≃ₗ[ℂ] τ.isotypic L.coaction :=
    (RationalComodule.evaluationEquiv (B := B) (U := U) (V := L.V) C.leviPoints τ.simple).trans
      (LinearEquiv.ofEq _ _ RationalComodule.range_evaluation)
  let E' : K ⊗[ℂ] W ≃ₗ[ℂ] δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction :=
    δ.multiplicityEvaluationEquiv (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction C.ambientPoints
  let j := E'.toLinearMap.comp ((TensorProduct.map m r).comp E.symm.toLinearMap)
  have hrange := F.isotypic_le_bottomLayerImage_of_highestWeight C
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq lam hchar δ τ ξ hδ hτ hocc
  exact ⟨j, E'.injective.comp ((TensorProduct.map_injective_of_flat_flat m r hm hr).comp
    E.symm.injective), fun v ↦ hrange (j v).property⟩

/-- A numerical multiplicity comparison suffices for the linear
bottom-layer embedding of two matching isotypic spaces. -/
theorem ABPTV.BottomLayerSubquotient.exists_isotypicEmbedding_of_multiplicity_le
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hchar : Q.HasLeviInfinitesimalCharacter L lam)
    (hHC : L.IsHarishChandra)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hm : letI := τ.action; letI := L.coaction
      letI := δ.action; letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) ≤
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) X.obj.V)) :
    ∃ j : τ.isotypic L.coaction →ₗ[ℂ] δ.isotypic (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction,
      Function.Injective j ∧
        ∀ v, (j v : X.obj.V) ∈ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  apply F.exists_isotypicEmbedding_of_multiplicityInjection C Eₐ Eₗ lam hchar δ τ ξ hδ hτ hocc
  letI := τ.action
  letI := L.coaction
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X).coaction
  let H := TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V
  let K := TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) X.obj.V
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Free ℂ H := Module.Free.of_divisionRing ℂ H
  letI : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  letI : FiniteDimensional ℂ H := (L.admissible hHC) τ.dim τ.action τ.simple
  letI : FiniteDimensional ℂ K := (ABPTV.admissible (P := P) ρX X) δ.dim δ.action δ.simple
  exact (finrank_le_iff_exists_linearMap (R := ℂ) (M := H) (M' := K)).mp hm

end ClassicalFPP
