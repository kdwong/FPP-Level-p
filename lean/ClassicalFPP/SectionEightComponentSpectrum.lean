import ClassicalFPP.SectionEightComponentParameter
import ClassicalFPP.SectionEightComponentChain

/-! The labelled Cartan character supplies the complete block spectrum. -/
noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP.SectionEight
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A g : Type} [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [IsKilling ℂ (ℂ ⊗[ℝ] g)] {P : CartanPair A g} {D : CompactWeightData P} {n : ℕ}
  (C : StarCoordinates D n) (hD : D.HasKillingNorm)
local notation "𝔤" => ℂ ⊗[ℝ] g
local notation "J" => Fin n ⊕ Fin n
local notation "σ" => complexificationConjugation g
local notation "opp" => opposite (n := n)
local notation "R" => orthogonalPairingRootVector (opp) opposite_twice
open SectionFour
variable {F : Type} [CommRing F] [HopfAlgebra ℂ F]
  {Q : ProperThetaStableParabolic P F} (V : BottomLayerCartan D Q)
  (S : Sites (Fin n)) (hg : V.compactGrading = C.diagonalElement S.unitaryGrade)
  (a : ℝ) (ha : 0 < a)
local notation "p₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) a)
local notation "q₀" => Finset.card (contentLevelIndexSet (Sites.unitaryGrade S) (-a))
local notation "t₀" => contentLevelIndex (Sites.unitaryGrade S) a
local notation "b₀" => contentNegativeLevelIndex (Sites.unitaryGrade S) a

namespace StarCoordinates
variable (ξ ν : Module.Dual ℂ D.h)
  (he : ξ + 2 • V.leviRhoCompact =
    C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))
  (u : ℝ)
  (B : UnitaryBlockDatum (contentLevelIndexSet S.unitaryGrade a).card
    (contentLevelIndexSet S.unitaryGrade (-a)).card)
  (hB : B.IsValid) (hw : B.lowestWeight = C.componentWeight S a ξ u)
  (hc : B.LabelledCharacter (C.componentParameter S a ν u))
local notation "δ₀" => (Sites.componentTrace S a ha - u)
local notation "w₀" => StarCoordinates.oriented C S (ν + Q.rhoU.comp V.includeCompact)

include hg he hw in
theorem unitary_top_site (i : Fin p₀) :
    (S.radius ((t₀) i) : ℝ) / 2 = unitaryTopSite B.lowestWeight i + (δ₀) := by
  rw [hw]
  exact C.component_top_site V S hg a ha ξ he u i

include hg he hw in
theorem unitary_bottom_site (j : Fin q₀) :
    (S.radius ((b₀) j) : ℝ) / 2 = unitaryBottomSite B.lowestWeight j + (δ₀) := by
  rw [hw]
  exact C.component_bottom_site V S hg a ha ξ he u j

include hg he hB hw hc in
theorem component_spectrum (k : Fin B.length) :
    BlockSpectrum S.content (w₀) (B.block k) (S.componentShift a ha (δ₀)) := by
  obtain ⟨L⟩ := S.component_labels a ha B (δ₀) hB
    (C.unitary_top_site V S hg a ha ξ he u B hw)
    (C.unitary_bottom_site V S hg a ha ξ he u B hw) (w₀)
    (by rw [C.component_parameter_shift V S hg a ha ν u]; exact hc)
  exact L.spectrum hB k

end StarCoordinates

end ClassicalFPP.SectionEight
