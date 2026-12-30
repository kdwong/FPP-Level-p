import ClassicalFPP.SectionEightComponentSpectrum
import ClassicalFPP.SectionEightTranslatedSymmetry

/-! Recovery of a valid oriented datum in the actual translated compact weight. -/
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

  (ho : StrictAnti S.val) (k : Fin n)
local notation "u₀" => Sites.rowTwist S a ha k
local notation "w₀" => StarCoordinates.oriented C S (ν + Q.rhoU.comp V.includeCompact)

include hg he ha in
theorem component_weight_eq :
    S.rowWeight a = C.componentWeight S a ξ (u₀) := by
  have extWeight (a b : UnitaryWeight p₀ q₀) (ht : a.top = b.top) (hb : a.bottom = b.bottom) :
      a = b := by
    cases a
    cases b
    exact congrArg₂ UnitaryWeight.mk ht hb
  apply extWeight
  · funext i
    have h := (S.rowTop_site a ha k i).symm.trans
      (C.component_top_site V S hg a ha ξ he (u₀) i)
    unfold unitaryTopSite at h
    linarith
  funext i
  have h := (S.rowBottom_site a ha k i).symm.trans
    (C.component_bottom_site V S hg a ha ξ he (u₀) i)
  unfold unitaryBottomSite at h
  linarith

include hg he ha ho in
theorem component_datum
    (hs : SymmetricDifferences S.content (fun i ↦ (w₀) i - S.content i)) :
    ∃ d : UnitaryBlockDatum p₀ q₀, d.IsValid ∧
      d.lowestWeight = C.componentWeight S a ξ (u₀) ∧
      d.LabelledCharacter (C.componentParameter S a ν (u₀)) := by
  obtain ⟨d,hd,hw,hc⟩ := S.recover_component a ha ho k (w₀) hs
  refine ⟨d,hd,hw.trans (C.component_weight_eq V S hg a ha ξ he k),?_⟩
  rw [← C.component_parameter_shift V S hg a ha ν (u₀)]
  exact hc

end StarCoordinates

end ClassicalFPP.SectionEight
