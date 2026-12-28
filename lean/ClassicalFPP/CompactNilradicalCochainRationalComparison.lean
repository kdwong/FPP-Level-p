import ClassicalFPP.CompactNilradicalLeviCohomology
import ClassicalFPP.RationalCochainAction

noncomputable section

open ClassicalFPP.LieCochain ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀)) (hB : AlgebraicPointsSeparate B)
  (Y : Representations.{u} (Q.compactLieAtLeviGroup hC))

local notation "N" => Q.u.comap P.k.incl
local notation "W" => Q.compactNilradicalLeviModule hC hB
local notation "Yₗ" => Q.compactNilradicalLeviRestriction hC hB Y
local notation "cN" => Q.compactPositiveRadicalCoaction hC hB
local notation "J" => Q.compactNilradicalComplexAtLevi hC hB Y
local notation "E" => Q.compactNilradicalCochainEval hC hB Y

private local instance compactNilradicalFinite : FiniteDimensional ℂ (W).V :=
  inferInstanceAs (FiniteDimensional ℂ N)

set_option maxHeartbeats 1000000 in
/-- Evaluation from the compact nilradical pair complex to alternating
cochains preserves the rational compact Levi action. -/
theorem compactNilradicalCochainEval_colinear (n : ℕ) :
    ((E n).toLinearMap.rTensor B).comp ((J).term n).coact =
      (cochainComodule cN Y.coaction hB n).coact.comp (E n).toLinearMap := by
  apply colinear_of_algebraicPoints hB
  intro p z
  let k := toConv p
  change E n (atPoint k.ofConv ((J).term n).coaction z) =
    atPoint k.ofConv (cochainComodule cN Y.coaction hB n) (E n z)
  rw [cochainComodule_atPoint]
  have h := cochainPairEval_atPoint hB W Yₗ k n z
  rw [Q.compactNilradicalLeviRestriction_coaction hC hB Y] at h
  change E n (atPoint k.ofConv ((J).term n).coaction z) =
    (atPoint k.ofConv Y.coaction).compAlternatingMap
      ((E n z).compLinearMap (atPoint (k⁻¹).ofConv (W).coaction)) at h
  rw [Q.compactNilradicalLeviModule_coaction hC hB] at h
  exact h

end ClassicalFPP.ProperThetaStableParabolic
