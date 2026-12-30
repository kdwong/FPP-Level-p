import ClassicalFPP.SectionEightComponentDual

/-! On either of the two rows the selected compact weight has real coordinates. -/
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
variable (ξ : Module.Dual ℂ D.h)
  (he : ξ + 2 • V.leviRhoCompact =
    C.weight S.val - 2 • (Q.rhoU.comp V.includeCompact))


include hg ha he in
theorem component_real_top (i : Fin p₀) : (C.basis.repr ξ ((t₀) i)).im = 0 := by
  have h := congrArg (fun v ↦ C.basis.repr v ((t₀) i)) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,
    C.unitary_compact_level V S hg a,C.top_radical V S hg a ha,weight,
    realCoordinateWeightMap_coefficients] at h
  have hr := congrArg Complex.im h
  norm_num [Complex.mul_im] at hr
  exact hr

include hg ha he in
theorem component_real_bottom (j : Fin q₀) : (C.basis.repr ξ ((b₀) j)).im = 0 := by
  have h := congrArg (fun v ↦ C.basis.repr v ((b₀) j)) he
  simp only [map_add,map_sub,Finsupp.add_apply,Finsupp.sub_apply,
    C.bottom_compact_level V S hg a,C.bottom_radical V S hg a ha,weight,
    realCoordinateWeightMap_coefficients] at h
  have hr := congrArg Complex.im h
  norm_num [Complex.mul_im] at hr
  exact hr

include hg ha he in
theorem component_lowest_eval (u : ℝ) (w : UnitaryWeight p₀ q₀)
    (hw : w = C.componentWeight S a ξ u) (H : D.h) :
    ξ (C.componentCartan S a H) =
      (C.componentDual S a w + C.componentTwist S a u) H := by
  rw [hw]
  exact C.componentDual_eval S a ha ξ u (C.component_real_top V S hg a ha ξ he)
    (C.component_real_bottom V S hg a ha ξ he) H

end StarCoordinates

end ClassicalFPP.SectionEight
