import ClassicalFPP.RightCohomologicalFiniteCoefficients
import AlgebraicFPP.HCForms
import AlgebraicFPP.HCBottomLayer
import AlgebraicFPP.HCSelectedCompactTypeHom

noncomputable section

set_option quotPrecheck false

open CategoryTheory Langlands.RealCoveringGroups TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

open Representations

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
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

variable (T : Representations.{u} (P.compactLiePair hC)) [FiniteDimensional ℂ T.V]
  (Z : Representations.{u} Q.leviPair)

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

/-- The finite coefficient condition holds for every occurring compact type
of the selected subquotient. -/
theorem exists_finite_coefficient_of_selected_hc
    
    {D : CompactWeightData P} (C : BottomLayerCartan D Q)
    (Z : Representations.{u} Q.leviPair) {X₀ : Langlands.HarishChandra.HC.{u} ρX.pair}
    (F : ABPTV.BottomLayerSubquotient Q Z X₀)
    (δ : CompactType A₀) (hocc : δ.Occurs (ABPTV.inCoordinates (P := P.pairCoordinates) ρX X₀).coaction) :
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
  obtain ⟨f, hf⟩ := C.exists_selectedCompactTypeHom_hc Z F δ hocc
  exact Q.exists_finite_coefficient_of_rightCohomologicalInduction hC hB T Z
    C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree f hf

end ClassicalFPP.ProperThetaStableParabolic
