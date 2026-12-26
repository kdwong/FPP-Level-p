import ClassicalFPP.GradedNilradicalFiniteCohomology
import ClassicalFPP.CompactNilradicalFiniteMultiplicities
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import ClassicalFPP.CompactHeckeIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option quotPrecheck false
set_option linter.unusedSectionVars false

open CategoryTheory Langlands.RealCoveringGroups ClassicalFPP.RationalComodule
open WithConv TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

open private thresholdCompactRestriction thresholdQuotientIncoming
  thresholdQuotientDifferential thresholdQuotientMultiplicity
  from ClassicalFPP.GradedNilradicalFiniteCohomology

universe u

variable {A₀ B g₀ V : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [LieAlgebra.IsSemisimple ℝ g₀] [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [AddCommGroup V] [Module ℂ V]
  {P : CartanPair A₀ g₀} {Q : ProperThetaStableParabolic P B} {D : CompactWeightData P}
  (C : BottomLayerCartan D Q) (X : HarishChandraAction P V)

local notation "A" => ℂ ⊗[ℝ] A₀
local notation "hA" => C.ambientPoints
local notation "hB" => C.leviPoints
local notation "Y" => GKModule.restrictCompact Q.compactPairRestriction X.toGKModule
local notation "K" => (GKModule.restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hA)
  (P.compactLiePair_adjoint hA)).obj X.toGKModule
local notation "Yₖ" => thresholdCompactRestriction Q (Y) hA
local notation "N" => P.k.comap Q.u.incl
local notation "E" => fun r ↦ ⋀[ℂ]^r (Q.u ⧸ (N).toSubmodule)
local notation "Dᵣ" => fun r ↦ Module.Dual ℂ (E r)
local notation "S" => fun r s ↦ (Q.filteredExteriorSubspace hB hA r s ⧸
  Q.filteredExteriorHigher hB hA r s)

private local instance (r : ℕ) : FiniteDimensional ℂ (E r) :=
  Module.Finite.of_basis ((Module.finBasis ℂ (Q.u ⧸ (N).toSubmodule)).exteriorPower r)

private theorem finite_source_of_nonempty_equiv {U W : Type u}
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]
    (he : Nonempty (U ≃ₗ[ℂ] W)) (hf : Module.Finite ℂ W) : Module.Finite ℂ U := by
  obtain ⟨e⟩ := he
  exact Module.Finite.equiv e.symm

/-- Nilradical cohomology of an admissible ambient Harish–Chandra module
has finite compact Levi multiplicities in every degree. -/
theorem finite_nilradicalCohomologyHom
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (hl₁ : l 1 = 1)
    {U : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (c : TauCeti.Comodule ℂ B U) (n : ℕ) :
    letI := c
    letI := (Q.nilradicalCohomology hB X.toGKModule n).coaction
    Module.Finite ℂ (Hom ℂ B U (Q.nilradicalCohomology hB X.toGKModule n).V) := by
  let _ := c
  apply Q.finite_nilradicalCohomologyMultiplicity_of_graded hB (Y) hA (U := U) hredB n
  intro a r _
  apply Q.finite_gradedMultiplicityCohomology_of_thresholdQuotients hB (Y) hA (U := U) hredB a r
  intro s
  letI := Q.transverseExteriorDualGradeCoaction hB hA r s
  let _ : FiniteDimensional ℂ (S r s) := inferInstance
  have he := Q.nonempty_compactNilradicalTensorMultiplicityCohomologyEquiv hA hB
    (Yₖ) (U := U) («S» := S r s) hredB a
  have hf := C.finite_compactNilradicalTensorHom hredA hredB l hl hl₁ (K) X.admissible a c
    (Q.transverseExteriorDualGradeCoaction hB hA r s)
  have hfinite := finite_source_of_nonempty_equiv he hf
  delta thresholdQuotientIncoming thresholdQuotientDifferential thresholdQuotientMultiplicity
  with_reducible_and_instances exact hfinite

private theorem finite_coordinateHom_of_lift (m : ℕ) (c : TauCeti.Comodule ℂ B (Fin m → ℂ))
    {W : Type u} [AddCommGroup W] [Module ℂ W] (d : TauCeti.Comodule ℂ B W)
    (h : let _ := d
         let _ := transport c (ULift.moduleEquiv : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))
         Module.Finite ℂ (Hom ℂ B (ULift.{u} (Fin m → ℂ)) W)) :
    let _ := c
    let _ := d
    Module.Finite ℂ (Hom ℂ B (Fin m → ℂ) W) := by
  let _ := c
  let _ := d
  let U := ULift.{u} (Fin m → ℂ)
  let e : U ≃ₗ[ℂ] (Fin m → ℂ) := ULift.moduleEquiv
  let _ := transport c e
  let p := transportHom c e
  let j : Hom ℂ B (Fin m → ℂ) W →ₗ[ℂ] Hom ℂ B U W :=
    { toFun := fun f ↦ f.comp p
      map_add' := fun f g ↦ Hom.add_comp f g p
      map_smul' := fun r f ↦ Hom.smul_comp r f p }
  letI : AddCommGroup (Hom ℂ B U W) := Module.addCommMonoidToAddCommGroup ℂ
  letI : Module.Finite ℂ (Hom ℂ B U W) := h
  exact Module.Finite.of_injective j fun f g he ↦
    Hom.ext fun x ↦ DFunLike.congr_fun he (ULift.up x)

/-- Every irreducible subquotient of actual nilradical cohomology is
a Harish–Chandra module for the original Levi pair. -/
theorem nilradicalCohomologySubquotient_isHarishChandra
    (hredA : IsLinearlyReductive.{u} A) (hredB : IsLinearlyReductive.{u} B)
    (l : WithConv (B →ₗ[ℂ] ℂ)) (hl : CompactHecke.IsLeftIntegral l) (hl₁ : l 1 = 1)
    (n : ℕ) (L : GKModule.{u} Q.leviPair) (hL : L.IsIrreducible)
    (hsub : GKModule.IsSubquotient L (Q.nilradicalCohomology hB X.toGKModule n)) :
    L.IsHarishChandra := by
  apply GKModule.harishChandra_of_separating_points
    hB hredB hL hsub
  intro m c _
  have hf := C.finite_nilradicalCohomologyHom X hredA hredB l hl hl₁
    (transport c (ULift.moduleEquiv : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))) n
  exact finite_coordinateHom_of_lift m c (Q.nilradicalCohomology hB X.toGKModule n).coaction hf

end ClassicalFPP.BottomLayerCartan
