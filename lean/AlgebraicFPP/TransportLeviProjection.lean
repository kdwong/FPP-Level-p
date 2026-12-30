import SharedGK.Modules.Basic
import AlgebraicFPP.TransportLeviRoots
import ClassicalFPP.SectionFourParabolicCartanProjectionTransport
import ClassicalFPP.LeviOppositeCartanProjection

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

include hd in
theorem levi_cartan :
    (j₁).comp t.e.toLieHom = d.levi.toLieHom.comp j₀ := by
  apply LieHom.ext
  intro X
  apply Subtype.ext
  change (t.e X).val = (d.levi (j₀ X)).val
  rw [t.eq, ← d.levi_eq,hd]
  rfl

include hp hd in
theorem levi_positive (x : U.leviPositiveRootSubalgebra) :
    d.levi x.val ∈ R.leviPositiveRootSubalgebra := by
  change (d.levi x.val).val ∈ positiveRootSubalgebra R.C.h R.C.positiveElement
  rw [← d.levi_eq,hd]
  exact t.map_positive hp x.property

include hp hd in
theorem levi_projection
    (p : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.l) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ R.C.h)
    (h : ∀ z, z.val - Umap j₁ (p z) ∈ Submodule.span ℂ
      {a | ∃ (x : R.leviPositiveRootSubalgebra) (v : UniversalEnvelopingAlgebra ℂ R.l),
        a = UniversalEnvelopingAlgebra.ι ℂ x.val * v}) :
    p.comp F₀ = (Umap t.e.toLieHom).comp U.leviOppositeCartanProjection :=
  leviCartanProjection_natural_of_maps R j₀ U.leviPositiveRootSubalgebra
    d.levi.toLieHom t.e.toLieHom (levi_cartan t d hd) (levi_positive t hp d hd)
    F₀ (fun z ↦ by
      change (TauCeti.UniversalEnvelopingAlgebra.mapEquiv ℂ d.levi).toAlgHom z.val = _
      rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom])
    U.leviOppositeCartanProjection U.leviOppositeCartanProjection_congruence p h

end ParabolicCoordinates
end ClassicalFPP
