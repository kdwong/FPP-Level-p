import ClassicalFPP.RightInductionPrescribedExactness
import ClassicalFPP.SelectedSubquotientExactSequence
import ClassicalFPP.PrescribedLeviAdmissibilityAndUniqueness
import ClassicalFPP.CompactFiniteHom
import ClassicalFPP.RightCohomologicalVanishing
import ClassicalFPP.CompactCoordinateHomEquiv
import AlgebraicFPP.HCBottomLayer

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 1100000

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.Representations ClassicalFPP.RationalComodule TauCeti.Comodule
open scoped TensorProduct

namespace ClassicalFPP.BottomLayerCartan

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρP : P.pairCoordinates.Presentation] {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  {D : CompactWeightData P} (C : BottomLayerCartan D Q)

local notation "A" => ℂ ⊗[ℝ] A₀
set_option hygiene false in
local notation "L" => Representations.{u} Q.leviPair
local notation "I" => Q.rightCohomologicalInductionFunctor Q.degree
set_option hygiene false in
local notation "HQ" => Representations.{u} P.pairCoordinates

local instance {W V : Type*} [AddCommMonoid W] [Module ℂ W]
    [AddCommMonoid V] [Module ℂ V] [TauCeti.Comodule ℂ B W] [TauCeti.Comodule ℂ B V] :
    AddCommGroup (Hom ℂ B W V) := Module.addCommMonoidToAddCommGroup ℂ

/-- Suppose a Levi module of a prescribed grading has a subquotient Y.
An irreducible constituent of the induction of Y containing the shifted
compact type survives in the induction of the original Levi module.
Surjectivity for the quotient follows by vanishing in higher degrees.
The inclusion is injective on the prescribed compact multiplicity. -/
theorem prescribed_induction_subquotient
    [FiniteDimensional ℂ (AlgebraicGroupLieAlgebra ℂ B)]
    (Eₐ : FiniteCoalgebraDecomposition A) (Eₗ : FiniteCoalgebraDecomposition B)
    (U Y : L) (δ : CompactType A₀) (τ : LeviCompactType B) (ξ : C.Weight)
    (hδ : D.IsHighestWeight δ (ξ + C.noncompactShift))
    (hτ : C.IsLeviHighestWeight τ ξ)
    (hscalar : ∀ x, U.action Q.gradingInLevi x = (ξ C.compactGrading) • x)
    (hfin : ∀ (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (c : TauCeti.Comodule ℂ B W), letI := c; letI := U.coaction; Module.Finite ℂ (Hom ℂ B W U.V))
    (hsub : Representations.IsSubquotient Y U)
    (X : Langlands.HarishChandra.HC.{u} ρP.pair)
    (hX' : (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).IsIrreducible)
    (hδX : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction)
    (hX'Y : Representations.IsSubquotient X.obj ((I).obj Y)) :
    Representations.IsSubquotient X.obj ((I).obj U) := by
  letI := Eₐ.decidable
  letI := Eₗ.decidable
  let l := CompactHecke.localUnit Eₗ.summand Eₗ.internal {Eₗ.trivial}
  have hl := CompactHecke.integralAtTrivial_left Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have h₁ := CompactHecke.integralAtTrivial_one Eₗ.summand Eₗ.internal Eₗ.trivial Eₗ.trivial_eq
  have hfinite_of_injective {M : L} (i : M ⟶ U) (hi : Function.Injective (linearMap i))
      (W : Type u) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (c : TauCeti.Comodule ℂ B W) :
      letI := c; letI := M.coaction; Module.Finite ℂ (Hom ℂ B W M.V) := by
    letI := c
    letI := M.coaction
    letI := U.coaction
    letI := hfin W c
    let i₀ := toComoduleHom (morphism_intertwines i)
    exact FiniteDimensional.of_injective (postcompose (U := W) i₀)
      (postcompose_injective i₀ hi)
  have habove {M : L} (i : M ⟶ U) (hi : Function.Injective (linearMap i)) :
      IsZero (Q.rightCohomologicalInduction (Q.degree + 1) M) :=
    Q.rightCohomologicalInduction_isZero_above_degree_of_finiteMultiplicity
      C.realAdjoint C.ambientPoints C.leviPoints Eₐ.summand Eₐ.internal Eₐ.finite
      Eₗ.summand Eₗ.internal Eₗ.finite Eₐ.trivial Eₐ.trivial_eq Eₗ.trivial Eₗ.trivial_eq
      M (hfinite_of_injective i hi) _ (Nat.lt_succ_self _)
  letI := τ.action
  letI := U.coaction
  have hfin₀ (m : ℕ) (c : TauCeti.Comodule ℂ B (Fin m → ℂ)) :
      letI := c
      Module.Finite ℂ (Hom ℂ B (Fin m → ℂ) U.V) := by
    let e : ULift.{u} (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) := ULift.moduleEquiv
    letI := c
    letI := transport c e
    letI := hfin _ (transport c e)
    exact Module.Finite.equiv (compactCoordinateHomEquiv c U.coaction)
  obtain ⟨M,i,q,hi,hq⟩ := hsub
  letI := δ.action
  letI := (ABPTV.inCoordinates (P := P.pairCoordinates) ρP X).coaction
  obtain ⟨δX,hδX₀⟩ := hδX
  let Sq := ShortComplex.mk (kernelInclusion q) q (kernelInclusion_comp q)
  have hSq : Sq.ShortExact :=
    ShortComplex.ShortExact.mk' ((shortComplex_exact_iff_range Sq).mpr (range_kernelInclusion q))
      (mono_of_injective _ (kernelInclusion_injective q)) (epi_of_surjective q hq)
  have hqi : Function.Injective (linearMap (kernelInclusion q ≫ i)) :=
    hi.comp (kernelInclusion_injective q)
  have hIq := Q.rightCohomologicalInduction_surjective_on_shortExact C.leviPoints l hl h₁ Sq hSq
    Q.degree (habove (kernelInclusion q ≫ i) hqi)
  have hX'M := hX'Y.of_surjective_morphism hX' ((I).map q) hIq
  let Si := ShortComplex.mk i (cokernelProjection i) (comp_cokernelProjection i)
  have hSi : Si.ShortExact :=
    ShortComplex.ShortExact.mk' ((shortComplex_exact_iff_range Si).mpr (ker_cokernelProjection i).symm)
      (mono_of_injective i hi) (epi_of_surjective _ (cokernelProjection_surjective i))
  have hIi := C.rightInduction_prescribedMultiplicity_injective_on_shortExact
    Eₐ Eₗ δ τ ξ hδ hτ Si hSi hscalar (hfin₀ τ.dim τ.action) (habove i hi)
  let eδ : ULift.{u} (Fin δ.dim → ℂ) ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI := transport δ.action eδ
  letI := ((I).obj M).coaction
  letI := ((I).obj U).coaction
  let p := transportHom δ.action eδ
  let j := comoduleInverse eδ p.map_coact
  refine hX'M.of_compactMultiplicity_injective hX' C.ambient_isLinearlyReductive
    (transport δ.action eδ) ((I).map i) ⟨δX.comp p, ?_⟩ ?_
  · intro he
    exact hδX₀ (LinearMap.ext fun x ↦ DFunLike.congr_fun he (ULift.up x))
  · intro s t he
    have he' : s.comp j = t.comp j := hIi (Hom.ext fun x ↦ DFunLike.congr_fun he (j x))
    exact Hom.ext fun x ↦ DFunLike.congr_fun he' x.down

end ClassicalFPP.BottomLayerCartan
