import ClassicalFPP.NormalizedCoinductionFiniteEvaluation
import ClassicalFPP.RightCohomologicalRelativeMultiplicity
import ClassicalFPP.PairTensorAdjunction
import ClassicalFPP.SelectedCompactTypeHom

noncomputable section

set_option quotPrecheck false

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)

local notation "MPair" => Q.compactLieAtLeviGroup hC
local notation "HPair" => Q.compactLeviTangentPair hC hB
local notation "H" => Q.compactLeviTangent hC
local notation "hP" => Q.compactLieAtLeviGroup_preservesBracket hC
local notation "hi" => Q.compactLeviTangentPair_adjoint hC hB
local notation "hinc" => Q.compactLeviTangentPair_inclusion hC hB
local notation "hder" => Q.compactLieAtLeviGroup_adjoint_differential hC
local notation "hFull" => Q.compactLeviTangentPair_full hC hB
local notation "res" => restrictLieFunctor (Q.compactLeviTangent hC).incl hinc hi
local notation "W" => LieCochain.relativeExteriorGKModule H MPair HPair hP hi hB hinc hder
local notation "U" => UniversalEnvelopingAlgebra ℂ

variable (T : GKModule.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : GKModule.{u} Q.leviPair)

local notation "Tₗ" => restrictCompact (Q.compactLiePairRestriction hC) T
local notation "J" => (restrictLieFunctor P.k.incl (P.compactLiePair_inclusion hC)
  (P.compactLiePair_adjoint hC)).obj
set_option hygiene false in
local notation "X" => Q.normalizedCoinduced.{u, u, u} Z
local notation "N" => Q.normalizedParabolic Z
local notation "Y" => (restrictLieFunctor P.k.incl (Q.compactLieAtLeviGroup_inclusion hC)
  (Q.compactLieAtLeviGroup_adjoint hC)).obj X

local instance : TauCeti.Comodule ℂ B (U Q.oppositeRadical) :=
  Q.oppositeRadicalEnvelopingCoaction
local instance : TauCeti.Comodule ℂ B (N).V := (N).coaction

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- An occurring compact type in normalized right cohomological induction
gives a nonzero compact Levi map into the normalized coinduced module. The
source is the tensor product of the
relative exterior power and
the restricted compact type. -/
theorem exists_compactCoefficient_of_rightCohomologicalInduction
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (n : ℕ) (f : T ⟶ J (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    let S := tensorProduct (W n) ((res).obj Tₗ) hB
    letI := S.coaction
    letI := (X).coaction
    ∃ q : Hom ℂ B S.V (X).V, q.toLinearMap ≠ 0 := by
  classical
  let TLevi : GKModule.{u} MPair := Tₗ
  letI : FiniteDimensional ℂ TLevi.V := by
    change FiniteDimensional ℂ T.V
    infer_instance
  let R := (tensorRight (finiteDualModule hB TLevi) hB).obj Y
  let K := LieCochain.relativePairCochainComplex H MPair HPair hP hi hB hinc hder R hFull
  let e := Q.rightCohomologicalInduction_compactHomIsoRelativeCohomology hC hB
    hCred hBred T Z n
  let τ := e.hom f
  have hτ : τ ≠ 0 := by
    intro h
    apply hf
    exact e.toLinearEquiv.injective (h.trans e.toLinearEquiv.map_zero.symm)
  have hnonzero : ¬ Subsingleton ((K).X n) := by
    intro hs
    letI := hs
    have he : (K).ExactAt n :=
      HomologicalComplex.ExactAt.of_isZero (ModuleCat.isZero_of_subsingleton _)
    letI := ModuleCat.subsingleton_of_isZero he.isZero_homology
    exact hτ (Subsingleton.elim _ _)
  obtain ⟨v, hv⟩ : ∃ v : (K).X n, v ≠ 0 := by
    by_contra! h
    exact hnonzero ⟨fun a b ↦ (h a).trans (h b).symm⟩
  let c := LieCochain.relativePairCochainHomEquiv H MPair HPair hP hi hB hinc hder R n
  let G := c.symm v
  have hG : G ≠ 0 := fun h ↦ hv (c.symm.injective (h.trans (c.symm.map_zero).symm))
  let Yₗ := (res).obj Y
  let T' : GKModule.{u} HPair := (res).obj TLevi
  letI : FiniteDimensional ℂ T'.V := by
    change FiniteDimensional ℂ T.V
    infer_instance
  let D := (tensorRight (finiteDualModule hB T') hB).obj Yₗ
  let i := fullCompactHomEquiv hFull (W n) D
  let F : W n ⟶ D := i.symm G
  have hF : F ≠ 0 := fun h ↦ hG (i.symm.injective (h.trans (i.symm.map_zero).symm))
  let S := tensorProduct (W n) T' hB
  let j := tensorDualHomLinearEquiv hB T' (W n) Yₗ
  let p : S ⟶ Yₗ := j.symm F
  have hp : p ≠ 0 := fun h ↦ hF (j.symm.injective (h.trans (j.symm.map_zero).symm))
  letI := S.coaction
  letI := (X).coaction
  let q : Hom ℂ B S.V (X).V := ⟨linearMap p, (morphism_intertwines p).2.symm⟩
  refine ⟨q, fun h ↦ hp (hom_ext h)⟩

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- An occurring compact type in normalized right cohomological induction
gives a nonzero compact Levi map into the twisted inducing module. The
source is a tensor product of a finite-dimensional part of the
opposite-nilradical enveloping algebra, the relative exterior power, and
the restricted compact type. -/
theorem exists_finite_coefficient_of_rightCohomologicalInduction
    (hCred : IsLinearlyReductive.{u} (ℂ ⊗[ℝ] A₀)) (hBred : IsLinearlyReductive.{u} B)
    (n : ℕ) (f : T ⟶ J (Q.rightCohomologicalInduction n Z)) (hf : f ≠ 0) :
    let S := tensorProduct (W n) ((res).obj Tₗ) hB
    letI := S.coaction
    ∃ m : ℕ, let E := Q.oppositeRadicalPBWSubcomodule hB m
      letI := tensor ℂ B E S.V
      ∃ (φ : Hom ℂ B (E ⊗[ℂ] S.V) (N).V) (a : E) (w : S.V),
        φ (a ⊗ₜ[ℂ] w) ≠ 0 := by
  classical
  let S := tensorProduct (W n) ((res).obj Tₗ) hB
  letI := S.coaction
  letI := (X).coaction
  obtain ⟨q, hq⟩ := Q.exists_compactCoefficient_of_rightCohomologicalInduction hC hB
    T Z hCred hBred n f hf
  obtain ⟨w, hw⟩ : ∃ w : S.V, q w ≠ 0 := by
    by_contra! h
    apply hq
    exact LinearMap.ext fun x ↦ h x
  obtain ⟨m, φ, a, ha⟩ := Q.exists_finite_oppositeEvaluation Z hB q w hw
  exact ⟨m, φ, a, w, ha⟩

/-- The finite coefficient condition holds for every occurring compact type
of the selected subquotient. -/
theorem exists_finite_coefficient_of_selected
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    {D : CompactWeightData P} (C : BottomLayerCartan D Q)
    (Z : GKModule.{u} Q.leviPair) {X₀ : HarishChandraAction P V}
    (F : BottomLayerSubquotient Q Z X₀)
    (δ : CompactType A₀) (hocc : δ.Occurs X₀.compactAction) :
    let hC := C.ambientPoints
    let hB := C.leviPoints
    let T := P.compactTypePairLift hC δ
    let M := Q.compactLieAtLeviGroup hC
    let H₀ := Q.compactLeviTangent hC
    let HPair₀ := Q.compactLeviTangentPair hC hB
    let hinc₀ := Q.compactLeviTangentPair_inclusion hC hB
    let hi₀ := Q.compactLeviTangentPair_adjoint hC hB
    let W₀ := LieCochain.relativeExteriorGKModule H₀ M HPair₀
      (Q.compactLieAtLeviGroup_preservesBracket hC) hi₀ hB hinc₀
      (Q.compactLieAtLeviGroup_adjoint_differential hC) Q.degree
    let Tₗ₀ := (restrictLieFunctor H₀.incl hinc₀ hi₀).obj
      (restrictCompact (Q.compactLiePairRestriction hC) T)
    let S := tensorProduct W₀ Tₗ₀ hB
    letI := S.coaction
    letI := (Q.normalizedParabolic Z).coaction
    ∃ m : ℕ, let E := Q.oppositeRadicalPBWSubcomodule hB m
      letI := tensor ℂ B E S.V
      ∃ (φ : Hom ℂ B (E ⊗[ℂ] S.V) (Q.normalizedParabolic Z).V) (a : E) (w : S.V),
        φ (a ⊗ₜ[ℂ] w) ≠ 0 := by
  let hC := C.ambientPoints
  let hB := C.leviPoints
  let T := P.compactTypePairLift hC δ
  let e : T.V ≃ₗ[ℂ] (Fin δ.dim → ℂ) := ULift.moduleEquiv
  letI : FiniteDimensional ℂ T.V := Module.Finite.equiv e.symm
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom Z F δ hocc
  exact Q.exists_finite_coefficient_of_rightCohomologicalInduction hC hB T Z
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree f hf

end ClassicalFPP.ProperThetaStableParabolic
