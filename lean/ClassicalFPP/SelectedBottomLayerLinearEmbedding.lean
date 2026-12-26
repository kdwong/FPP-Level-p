import ClassicalFPP.SelectedBottomLayerIsotypic
import ClassicalFPP.CompactCoalgebraDecomposition
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.CompactQuotientLeviType
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section

open CategoryTheory LieAlgebra Module Langlands.RealCoveringGroups
open ClassicalFPP.GKModule ClassicalFPP.RationalComodule ClassicalFPP.LieCochain
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  (C : BottomLayerCartan D Q) {X : HarishChandraAction P V}
  {L : GKModule.{u} Q.leviPair} (F : BottomLayerSubquotient Q L X)

local notation "A" => ℂ ⊗[ℝ] A₀

local instance {S U W : Type*} [CommRing S] [HopfAlgebra ℂ S]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]
    [TauCeti.Comodule ℂ S U] [TauCeti.Comodule ℂ S W] :
    AddCommGroup (TauCeti.Comodule.Hom ℂ S U W) := Module.addCommMonoidToAddCommGroup ℂ

/-- A compact Levi type whose shifted weight is an ambient highest weight
has dimension at most the dimension of the ambient type. The quotient
defining compact nilradical coinvariants provides the comparison. -/
theorem BottomLayerCartan.leviType_dim_le_of_shifted_highestWeight
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) : τ.dim ≤ δ.dim := by
  let T := P.compactTypePairLift C.ambientPoints δ
  let e₀ : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e₀.symm
  obtain ⟨v, hv, hcart, hpos⟩ :=
    P.compactTypePairLift_highest C.ambientPoints D δ _ hδ
  obtain ⟨e, _⟩ := C.compactPair_nilradical_equiv_determinantTwist T
    (P.compactTypePairLift_irreducible C.ambientPoints δ) _ v hv hcart hpos τ ξ hτ rfl
  let OT := Q.compactOppositeTypeCoefficient C.ambientPoints C.leviPoints T
  let R := actionCoinvariantRelations
    (OT.action.toLinearMap.comp Q.compactOppositeNilradical.incl.toLinearMap)
  let p : T.V →ₗ[ℂ] (Fin τ.dim → ℂ) := e.toLinearMap.comp R.mkQ
  have hp : Function.Surjective p := e.surjective.comp R.mkQ_surjective
  have h := LinearMap.finrank_le_finrank_of_surjective hp
  rw [e₀.finrank_eq] at h
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using h

/-- An injection on the two multiplicity spaces gives an injection of the
full isotypic spaces into the actual selected bottom layer, provided the
highest weights differ by the noncompact shift. -/
theorem BottomLayerSubquotient.exists_isotypicEmbedding_of_multiplicityInjection
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hchar : Q.HasLeviInfinitesimalCharacter L lam)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hm : letI := τ.action; letI := L.coaction
      letI := δ.action; letI := X.compactAction
      ∃ m : TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V →ₗ[ℂ]
          TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) V, Function.Injective m) :
    ∃ j : τ.isotypic L.coaction →ₗ[ℂ] δ.isotypic X.compactAction,
      Function.Injective j ∧
        ∀ v, (j v : V) ∈ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  letI := τ.action
  letI := L.coaction
  letI := δ.action
  letI := X.compactAction
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let U := Fin τ.dim → ℂ
  let W := Fin δ.dim → ℂ
  let H := TauCeti.Comodule.Hom ℂ B U L.V
  let K := TauCeti.Comodule.Hom ℂ A W V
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
  let E' : K ⊗[ℂ] W ≃ₗ[ℂ] δ.isotypic X.compactAction :=
    δ.multiplicityEvaluationEquiv X.compactAction C.ambientPoints
  let j := E'.toLinearMap.comp ((TensorProduct.map m r).comp E.symm.toLinearMap)
  have hrange := F.isotypic_le_bottomLayerImage_of_highestWeight C
    Eₐ.summand Eₐ.internal Eₐ.finite Eₗ.summand Eₗ.internal Eₗ.finite
    Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq lam hchar δ τ ξ hδ hτ hocc
  exact ⟨j, E'.injective.comp ((TensorProduct.map_injective_of_flat_flat m r hm hr).comp
    E.symm.injective), fun v ↦ hrange (j v).property⟩

/-- A numerical multiplicity comparison suffices for the linear
bottom-layer embedding of two matching isotypic spaces. -/
theorem BottomLayerSubquotient.exists_isotypicEmbedding_of_multiplicity_le
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (lam : Module.Dual ℂ Q.C.h) (hchar : Q.HasLeviInfinitesimalCharacter L lam)
    (hHC : L.IsHarishChandra)
    (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ) (hocc : τ.Occurs L.coaction)
    (hm : letI := τ.action; letI := L.coaction
      letI := δ.action; letI := X.compactAction
      Module.finrank ℂ (TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V) ≤
        Module.finrank ℂ (TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) V)) :
    ∃ j : τ.isotypic L.coaction →ₗ[ℂ] δ.isotypic X.compactAction,
      Function.Injective j ∧
        ∀ v, (j v : V) ∈ F.bottomLayerImage C.ambientPoints C.leviPoints := by
  apply F.exists_isotypicEmbedding_of_multiplicityInjection C Eₐ Eₗ lam hchar δ τ ξ hδ hτ hocc
  letI := τ.action
  letI := L.coaction
  letI := δ.action
  letI := X.compactAction
  let H := TauCeti.Comodule.Hom ℂ B (Fin τ.dim → ℂ) L.V
  let K := TauCeti.Comodule.Hom ℂ A (Fin δ.dim → ℂ) V
  letI : AddCommGroup H := Module.addCommMonoidToAddCommGroup ℂ
  letI : AddCommGroup K := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Free ℂ H := Module.Free.of_divisionRing ℂ H
  letI : Module.Free ℂ K := Module.Free.of_divisionRing ℂ K
  letI : FiniteDimensional ℂ H := (L.admissible hHC) τ.dim τ.action τ.simple
  letI : FiniteDimensional ℂ K := X.admissible δ.dim δ.action δ.simple
  exact (finrank_le_iff_exists_linearMap (R := ℂ) (M := H) (M' := K)).mp hm

end ClassicalFPP
