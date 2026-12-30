import SharedGK.Modules.Basic
import AlgebraicFPP.TransportLeviProjection

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP
open RationalComodule SectionFour SectionTen
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B I J g h : Type}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [CommRing I] [HopfAlgebra ℂ I] [CommRing J] [HopfAlgebra ℂ J]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [IsSemisimple ℝ h]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] [IsKilling ℂ (ℂ ⊗[ℝ] h)]
  {P : CartanPair A g} [P.pairCoordinates.Presentation]
  {S : CartanPair B h} [S.pairCoordinates.Presentation]
  {R : ProperThetaStableParabolic P I} [R.ambientPair.Presentation]
  {U : ProperThetaStableParabolic S J} [U.ambientPair.Presentation]


namespace ParabolicCoordinates

variable (t : CartanTransport U.C.h R.C.h)
  (hp : t.Positive U.C.positiveElement R.C.positiveElement) (hg : t.e U.grading = R.grading)

variable (d : ParabolicCoordinates R U) (hd : d.lie = t.F)
local notation "j₀" => LieSubalgebra.inclusion U.cartan_le_levi
local notation "j₁" => LieSubalgebra.inclusion R.cartan_le_levi
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "F₀" => envelopingCenterMapOfLieEquiv d.levi

include hg hp in
theorem levi_evaluation (ξ : Module.Dual ℂ R.C.h) :
    (cartanEnvelopingEvaluation (ξ + R.rhoL)).comp (Umap t.e.toLieHom) =
      cartanEnvelopingEvaluation (t.dualEquiv.symm ξ + U.rhoL) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro H
  change cartanEnvelopingEvaluation (ξ + R.rhoL)
      (Umap t.e.toLieHom (UniversalEnvelopingAlgebra.ι ℂ H)) =
    cartanEnvelopingEvaluation (t.dualEquiv.symm ξ + U.rhoL) (UniversalEnvelopingAlgebra.ι ℂ H)
  rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, cartanEnvelopingEvaluation_ι,
    cartanEnvelopingEvaluation_ι]
  have he : ξ + R.rhoL = t.dualEquiv (t.dualEquiv.symm ξ + U.rhoL) := by
    rw [map_add, LinearEquiv.apply_symm_apply, transport_rhoL t hp hg]
  rw [he]
  exact t.dualEquiv_apply _ H

include hp hg hd in
/-- The full Levi parameter is preserved, including the value on the
centre of the Levi Lie algebra. -/
theorem levi_character (hJ : AlgebraicPointsSeparate J)
    (Z : Representations.{0} R.leviPair) (ξ : Module.Dual ℂ R.C.h)
    (hχ : R.HasLeviInfinitesimalCharacter Z ξ) :
    U.HasLeviInfinitesimalCharacter (d.on_levi.pull hJ Z) (t.dualEquiv.symm ξ) := by
  obtain ⟨p,hs,hχ⟩ := hχ
  refine ⟨U.leviOppositeCartanProjection,U.leviOppositeCartanProjection_congruence,?_⟩
  change HasInfinitesimalCharacter Z.action
    ((cartanEnvelopingEvaluation (ξ + R.rhoL)).comp p) at hχ
  change HasInfinitesimalCharacter (Z.action.comp d.levi.toLieHom)
    ((cartanEnvelopingEvaluation (t.dualEquiv.symm ξ + U.rhoL)).comp
      U.leviOppositeCartanProjection)
  have h := HasInfinitesimalCharacter.comp_lieEquiv d.levi hχ
  rw [AlgHom.comp_assoc,levi_projection t hp d hd p hs,← AlgHom.comp_assoc,
    levi_evaluation t hp hg] at h
  exact h

end ParabolicCoordinates
end ClassicalFPP
