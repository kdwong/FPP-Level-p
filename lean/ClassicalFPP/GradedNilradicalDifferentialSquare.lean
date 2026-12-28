import ClassicalFPP.NilradicalCohomologyFiltration
import ClassicalFPP.LieCochainPair

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace ClassicalFPP.ProperThetaStableParabolic

universe u

variable {A₀ B g₀ : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} [P.pairCoordinates.Presentation] (Q : ProperThetaStableParabolic P B) [Q.ambientPair.Presentation]
  (hB : AlgebraicPointsSeparate B) (X : Representations.{u} Q.ambientPair)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀))

local notation "N" => P.k.comap Q.u.incl
local notation "T" => Q.u ⧸ (N).toSubmodule
local notation "G" => Q.gradedNilradicalCochainCoaction hB X hC
local notation "d" => Q.gradedNilradicalDifferential hB X hC

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The differential on each fixed transverse degree squares to zero. -/
theorem gradedNilradicalDifferential_square_zero (a r : ℕ) :
    let _ := G a r
    let _ := G (a + 1) r
    let _ := G (a + 2) r
    (d (a + 1) r).toLinearMap.comp (d a r).toLinearMap = 0 := by
  dsimp only
  apply LinearMap.ext
  intro z
  let ρ := Q.compactRadicalCochainCoefficient X r
  let b := (LieAlgebra.ad ℂ N).toLinearMap
  have hρ (x y : N) (v : (⋀[ℂ]^r T) →ₗ[ℂ] X.V) :
      ρ x (ρ y v) = ρ (b x y) v + ρ y (ρ x v) := by
    have h := LinearMap.congr_fun (ρ.map_lie x y) v
    change (ρ ⁅x, y⁆) v = ρ x (ρ y v) - ρ y (ρ x v) at h
    exact (eq_sub_iff_add_eq.mp h).symm
  change LieCochain.differential ρ.toLinearMap b (a + 1)
    (LieCochain.differential ρ.toLinearMap b a z) = 0
  exact LieCochain.differential_square_zero ρ.toLinearMap b
    (fun x y ↦ (lie_skew y x).symm) hρ (fun x y z ↦ leibniz_lie x y z) a z

end ClassicalFPP.ProperThetaStableParabolic
