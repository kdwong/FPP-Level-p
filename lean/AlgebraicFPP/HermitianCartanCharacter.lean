import AlgebraicFPP.HCForms
import AlgebraicFPP.CompactAdjointProjection

/-! Invariance of a real infinitesimal character under the Cartan
involution follows directly from a nondegenerate invariant
Hermitian form. Only stability of the Cartan under the compact
adjoint is required. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra LieModule Langlands.RealCoveringGroups UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate Classical
set_option autoImplicit false
set_option maxRecDepth 3100
set_option maxHeartbeats 410000
set_option quotPrecheck false

namespace ClassicalFPP
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)]
  {P : CartanPair A g} [ρP : P.pairCoordinates.Presentation]

local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
local notation "σ" => complexificationConjugation g
local notation "adj" => complexEnvelopingAdjoint g
local notation "θ" => complexificationLieEquiv P.theta

/-- On a stable Cartan the compact adjoint and the given
Hermitian adjoint act by the same conjugation on the central
character. Their composition is the Cartan involution. -/
theorem ABPTV.InvariantHermitianForm.cartan_character
    (C : PositiveCartan (ℂ ⊗[ℝ] g)) (hC : P.StableCartan C)
    {X : HC.{0} ρP.pair} (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    [Nontrivial X.obj.V] (Λ : C.DominantRealParameter) (hΛ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter) :
    Λ.centralCharacter.comp (envelopingCenterMapOfLieEquiv (θ)) = Λ.centralCharacter := by
  ext z
  have h := (P.compactAdjoint_character C hC Λ (centralAdjoint z)).trans
    (H.centralAdjoint_character hH hΛ (centralAdjoint z)).symm
  rw [centralAdjoint_involutive] at h
  exact h

namespace SectionSix

variable {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation]
  (C : BottomLayerCartan D Q)

/-- The conclusion holds for every representative of the
infinitesimal character, including singular representatives. -/
theorem hermitian_character_of_stableCartan (hC : P.StableCartan Q.C)
    {X : HC.{0} ρP.pair} [Nontrivial X.obj.V]
    (H : ABPTV.InvariantHermitianForm ρP X) (hH : H.Nondegenerate)
    (Λ : Q.C.DominantRealParameter) (hΛ : HasInfinitesimalCharacter X.obj.lieAction Λ.centralCharacter)
    (x : Dual ℂ Q.C.h) (hx : HasInfinitesimalCharacter X.obj.lieAction (Q.C.centralCharacter x)) :
    Q.C.centralCharacter (x.comp C.thetaCartan) = Q.C.centralCharacter x := by
  have he : Q.C.centralCharacter x = Λ.centralCharacter := by
    ext z
    obtain ⟨v,hv⟩ := exists_ne (0 : X.obj.V)
    exact smul_left_injective ℂ hv ((hx z v).symm.trans (hΛ z v))
  rw [← centralCharacter_cartan_twist,he]
  exact H.cartan_character Q.C hC hH Λ hΛ

end SectionSix
end ClassicalFPP
