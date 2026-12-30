import AlgebraicFPP.OrdinaryCartanOpposite
import AlgebraicFPP.OppositeLineTransfer
import AlgebraicFPP.RegularParameterLine

/-! Knapp–Stein comparison in the ordinary family at a possibly singular parameter. -/

noncomputable section

open CategoryTheory LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry

attribute [local instance] LieRing.ofAssociativeRing

open Langlands.HarishChandra ClassicalFPP.ABPTV ClassicalFPP.RationalComodule ClassicalFPP.SectionSeven
set_option maxRecDepth 5000
variable {A₀ B O T g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [CommRing O] [HopfAlgebra ℂ O]
  [CommRing T] [HopfAlgebra ℂ T] {P : CartanPair A₀ g₀} [ρX : P.pairCoordinates.Presentation]
  {Q : ProperThetaStableParabolic P B} [Q.ambientPair.Presentation] {D : CompactWeightData P}
  {C : BottomLayerCartan D Q} {alpha : Module.Dual ℂ D.h}
  {G : CartanGeometry Q D C alpha} (J : InductionGeometry G O T)


variable (Z : Representations.{0} J.leviPair) (ν : Module.Dual ℂ G.splitSpace)

local notation "θK" => cartanEquivariant_of_connected (P := P) C.ambientConnected

/-- For the two opposite parabolics we use the same parameter on the
split center. The projection on the opposite side already incorporates
the Cartan involution. -/
def oppositeFamily (μ : Module.Dual ℂ G.splitSpace) :
    Bool → Representations.{0} P.pairCoordinates
  | false => J.data.ordinaryFrom Z μ
  | true => J.oppositeOrdinaryFrom Z μ

/-- It suffices that comparison be an isomorphism off countably many
exceptional values in each of finitely many nonzero directions. -/
theorem hasRegularOppositeLine_of_hyperplanes
    {ι : Type*} [Finite ι] (F : ι → Module.Dual ℂ (Module.Dual ℂ G.splitSpace))
    (hn : ∀ i, F i ≠ 0) (E : ι → Set ℂ) (hc : ∀ i, (E i).Countable)
    (hr : ∀ μ, (∀ i, F i μ ∉ E i) →
      Nonempty (J.data.ordinaryFrom Z μ ≅ J.oppositeOrdinaryFrom Z μ)) :
    J.HasRegularOppositeLine Z ν := by
  obtain ⟨z, hz⟩ := exists_line_infinite_regular F hn E hc ν
    (fun μ ↦ Nonempty (J.data.ordinaryFrom Z μ ≅ J.oppositeOrdinaryFrom Z μ)) hr
  refine ⟨z, hz.mono ?_⟩
  intro t ht
  change Nonempty (J.data.ordinaryFrom Z (ν + t • z) ≅ J.oppositeOrdinaryFrom Z (ν + t • z)) at ht
  obtain ⟨e⟩ := ht
  obtain ⟨a⟩ := J.oppositeOrdinaryFrom_iso Z (ν + t • z)
  have hu : -ν + t • (-z) = -(ν + t • z) := by rw [smul_neg, neg_add]
  change Nonempty (J.data.ordinaryFrom Z (ν + t • z) ≅
    twisted (θK) (J.data.ordinaryFrom Z (-ν + t • (-z))))
  rw [hu]
  exact ⟨e ≪≫ a.symm⟩

/-- Two-sided regularity of the normalized exchange operators away
from the exceptional hyperplanes supplies the required comparison.
Regularity at the prescribed parameter is unnecessary. -/
theorem hasRegularOppositeLine_of_knappStein
    (A : AlgebraicKnappSteinFamily (J.oppositeFamily Z))
    {ι : Type*} [Finite ι] (F : ι → Module.Dual ℂ (Module.Dual ℂ G.splitSpace))
    (hn : ∀ i, F i ≠ 0) (E : ι → Set ℂ) (hc : ∀ i, (E i).Countable)
    (hr : ∀ μ, (∀ i, F i μ ∉ E i) →
      A.regular μ false true ∧ A.regular μ true false) :
    J.HasRegularOppositeLine Z ν := by
  apply J.hasRegularOppositeLine_of_hyperplanes Z ν F hn E hc
  intro μ hμ
  obtain ⟨h₁, h₂⟩ := hr μ hμ
  exact ⟨A.exchangeIso μ false true h₁ h₂⟩

end ClassicalFPP.OrdinaryInduction.SRV.InductionGeometry
